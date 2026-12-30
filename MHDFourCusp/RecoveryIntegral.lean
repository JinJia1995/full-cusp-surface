import MHDFourCusp.RecoveryHits
import RawMeasure

/-!
# The recovered derivatives in the spatial energy

Integrate on the pressure cell. The constant in this estimate is
uniform in time and in the minimum spacing. The only source used
in the estimate for a recovered derivative is one order lower.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box)
open Top (Tube)
open scoped ContDiff

def reducedSq (q : Chart) (α : Word) (x : Point) := ‖fine (reduced q α x)‖^2

def fineFactor (M L : ℝ) := 10 * TopTest.Jet.fineCost (Fin 2) M L

theorem fineFactor_nonneg (M L : ℝ) : 0 ≤ fineFactor M L :=
  mul_nonneg (by norm_num) (TopTest.Jet.fineCost_nonneg _ _ _)

variable {q : Chart} {x : Point} {α : Word} {u : State} {r R δ B M L C D c₀ : ℝ} {K : Set Q}

theorem Bounds.fine_estimate (g : Bounds q.e u r R δ B M L C K) (h : Smooth q x)
    (hk : state q x ∈ K) (hj : q.J x ≤ 1) (hn : 2 ≤ α.length) :
    Top.fineSq q α x ≤ fineFactor M L * (reducedSq q α x + hitSq q α x) := by
  obtain ⟨a,_,hh⟩ := g.test.estimates
  obtain ⟨he,_⟩ := hh _ hk h.valid.positive.le hj
  let j := h.tested hn 1
  have hf := g.test.form _ hk
  rw [show Top.form (state q x) = j.A from rfl] at hf
  rw [show (symbols q.e).coeff (state q x) = j.c from rfl] at he
  have hs : j.fineRows ≤ 5 * ‖fine (remainder q α x)‖^2 := by
    have hp := StripNorm.Frozen.fine_le_pack j
    norm_num [Fintype.card_fin] at hp
    exact hp
  have hm : ‖fine (remainder q α x)‖^2 ≤ 2 * (reducedSq q α x + hitSq q α x) := by
    rw [remainder_split h, map_sub]
    have hl : ‖fine (hits q α x)‖ ≤ ‖hits q α x‖ :=
      (norm_fst_le (hits q α x).2).trans (norm_snd_le (hits q α x))
    exact (StripNorm.sub_sq_bound _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hl 2)) zero_le_two)
  have hr := hs.trans (mul_le_mul_of_nonneg_left hm (by norm_num))
  refine (j.fine_square he hf).trans
    ((mul_le_mul_of_nonneg_left hr (TopTest.Jet.fineCost_nonneg _ _ _)).trans_eq ?_)
  unfold fineFactor
  ring

theorem hits_smooth (h : Smooth q x) (α : Word) :
    ContDiffAt ℝ ∞ (hits q α) x := by
  have hs := (op_smooth h.regular).comp x h.packed
  have hi (i : Index) : ContDiffAt ℝ ∞
      (fun z => insertion (normal q (α.erase i) z)) x := by
    refine contDiffAt_pi.mpr fun j => ?_
    by_cases hj : j = normalIndex
    · subst j
      simp only [insertion, Pi.single_eq_same, Frame.embed_apply]
      exact (contDiffAt_const (c := (0 : State))).prodMk
        ((contDiffAt_const (c := (0 : Normal.Geometry (Fin 2)))).prodMk (jet_smooth h.packed (normalIndex :: α.erase i)).snd.snd)
    · simp only [insertion, Pi.single_apply, hj, if_false]
      exact contDiffAt_const
  unfold hits
  simp only [← Nat.cast_smul_eq_nsmul ℝ]
  exact ContDiffAt.sum (f := fun i z => (α.count i : ℝ) • hit q α i z)
    fun i _ => contDiffAt_const.smul ((step_smooth hs i).clm_apply (hi i))

variable {b : Box} {cut : ℝ → ℝ} {t : ℝ}

private theorem joint_sum {I : Type} [Fintype I] {f : I → Point → ℝ}
    (hf : ∀ i, b.Joint (f i)) : b.Joint (fun x => ∑ i, f i x) :=
  continuousOn_finset_sum (f := fun i (p : ℝ × PressureEnergy.Space) => f i (PressureEnergy.event p.1 p.2))
    Finset.univ (fun i _ => hf i)

private theorem mass_sum {I : Type} [Fintype I] {f : I → Point → ℝ}
    (hf : ∀ i, b.Joint (f i)) (ht : t ∈ Icc b.start b.stop) :
    b.mass (fun x => ∑ i, f i x) t = ∑ i, b.mass (f i) t := by
  simp only [PressureEnergy.Box.mass, Finset.mul_sum]
  exact MeasureTheory.integral_finset_sum Finset.univ (fun i _ => (hf i).integrable ht)

theorem normal_joint (h : Strip b q cut) (β : Word) : b.Joint (normalSq q β) :=
  PressureEnergy.Box.Joint.of_at fun s hs z hz =>
    (jet_smooth (h.smooth s hs z hz).packed (normalIndex :: β)).snd.snd.continuousAt.norm.pow 2

theorem lower_joint (h : Strip b q cut) (β : Word) : b.Joint (lowerSq q β) := by
  refine PressureEnergy.Box.Joint.of_at fun s hs z hz => ?_
  have he := (h.smooth s hs z hz).error_smooth β
  exact (he.snd.fst.fst.prodMk he.snd.fst.snd.fst).continuousAt.norm.pow 2

theorem hits_joint (h : Strip b q cut) (α : Word) : b.Joint (hitSq q α) :=
  PressureEnergy.Box.Joint.of_at fun s hs z hz =>
    (hits_smooth (h.smooth s hs z hz) α).continuousAt.norm.pow 2

theorem reduced_joint (h : Strip b q cut) (α : Word) : b.Joint (reducedSq q α) := by
  have he : b.Joint (fun x => ‖fine (remainder q α x + hits q α x)‖^2) := by
    refine PressureEnergy.Box.Joint.of_at fun s hs z hz => ?_
    have hh := h.smooth s hs z hz
    exact ((hh.remainder_smooth α).add (hits_smooth hh α)).snd.fst.continuousAt.norm.pow 2
  refine ContinuousOn.congr he ?_
  intro p hp
  simp only [reducedSq, remainder_split (h.smooth p.1 hp.1 p.2 hp.2), sub_add_cancel]

/-- Smallness of the scalar shift in the projected normal matrix. -/
def Small (b : Box) (q : Chart) (δ : ℝ) :=
  b.On (fun x => |q.J x * (Top.c q x).σ| ≤ δ)

/-- The scalar small-shift condition follows from the low bound on
(V,W) near the plane solution. The same radius works on all strips
in this compact range, including strips approaching zero spacing. -/
theorem Bounds.small_near_plane {e : PressureRows.Eigen} (g : Bounds e u r R δ B M L C K) :
    ∃ η > (0:ℝ), ∀ {q : Chart} {b : Box} {cut : ℝ → ℝ} {D c₀ : ℝ},
      q.e = e → Tube b q cut u r R D c₀ →
      b.On (fun x => ‖(state q x).2.2‖ ≤ η) → Small b q δ := by
  obtain ⟨η,hη,hsmall⟩ := (symbols e).shift_small g.compact g.test.regular g.positive
  refine ⟨η,hη,?_⟩
  intro q b cut D c₀ he h hv t ht z hz
  subst e
  have hk := g.in_domain (h.close t ht z hz) (h.bounded t ht z hz)
  exact (hsmall _ hk (hv t ht z hz)).trans (half_le_self g.positive.le)

namespace Bounds
variable (g : Bounds q.e u r R δ B M L C K) (h : Tube b q cut u r R D c₀)
include g h

theorem normal_mass (hs : Small b q δ) (ht : t ∈ Icc b.start b.stop) (β : Word) :
    b.mass (normalSq q β) t ≤ B^2 *
      (stateCost M L * (Top.energy b q (none :: β) t +
        ∑ i, Top.energy b q (sideIndex i :: β) t) +
       geoCost M L * (∑ i, b.mass (Geometry.current q (sideIndex i :: β) .t) t) +
       b.mass (lowerSq q β) t) := by
  have ht₁ := (h.top_current (none :: β)).joint .t
  have hy (i) := (h.top_current (sideIndex i :: β)).joint .t
  have hg (i) := (h.geometric (sideIndex i :: β)).joint .t
  have he := (ht₁.add (joint_sum hy)).const_mul (stateCost M L)
  have hf := (joint_sum hg).const_mul (geoCost M L)
  have hl := lower_joint h.toStrip β
  have hb := (normal_joint h.toStrip β).mass_le (((he.add hf).add hl).const_mul (B^2))
    (fun s ha z hz => g.estimate (h.smooth s ha z hz)
      (g.in_domain (h.close s ha z hz) (h.bounded s ha z hz)) (h.upper s ha z hz)
      (hs s ha z hz) β) ht
  rw [b.mass_const_mul, (he.add hf).mass_add hl ht, he.mass_add hf ht,
    b.mass_const_mul, b.mass_const_mul, ht₁.mass_add (joint_sum hy) ht,
    mass_sum hy ht, mass_sum hg ht] at hb
  exact hb

theorem hit_mass (ht : t ∈ Icc b.start b.stop) (α : Word) :
    b.mass (hitSq q α) t ≤ (α.length : ℝ) * (C * D)^2 *
      ∑ i, (α.count i : ℝ) * b.mass (normalSq q (α.erase i)) t := by
  have hn (i) := (normal_joint h.toStrip (α.erase i)).const_mul (α.count i : ℝ)
  have hb := (hits_joint h.toStrip α).mass_le
    ((joint_sum hn).const_mul ((α.length : ℝ) * (C * D)^2))
    (fun s ha z hz => g.hits_bound (h.smooth s ha z hz)
      (g.in_domain (h.close s ha z hz) (h.bounded s ha z hz)) (h.derivative s ha z hz) α) ht
  rw [b.mass_const_mul, mass_sum hn ht] at hb
  simpa only [b.mass_const_mul] using hb

theorem fine_mass (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ α.length) :
    b.mass (Top.fineSq q α) t ≤
      fineFactor M L * (b.mass (reducedSq q α) t + b.mass (hitSq q α) t) := by
  have hr := reduced_joint h.toStrip α
  have hh := hits_joint h.toStrip α
  rw [← hr.mass_add hh ht, ← b.mass_const_mul]
  exact (h.fine_joint α).mass_le ((hr.add hh).const_mul _)
    (fun s ha z hz => g.fine_estimate (h.smooth s ha z hz)
      (g.in_domain (h.close s ha z hz) (h.bounded s ha z hz)) (h.upper s ha z hz) hn) ht

end Bounds
end MHDFourCusp.MHD.PressureWord.Recovery
end
