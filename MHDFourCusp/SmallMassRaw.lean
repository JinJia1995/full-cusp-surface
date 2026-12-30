import MHDFourCusp.SmallDensityScale
import MHDFourCusp.PressureEntryCost

/-!
# Cost of changing the unit of pressure in the strip norm

Only the spacing and tilt squares, including the tilt divided by
the spacing in the highest order, acquire the factor ε². In
particular estimating the incoming energy by the spatial data
costs no inverse power of ε. In the reverse direction one power
of ε is lost for the unsquared geometry.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallDensity
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open LowerMatrix (normalized)
open Hierarchy (weighted positive energy constant)
open Cusp.Equivalence (Compare)
open Top (Tube)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L ε : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}


def direct (ε : ℝ) (b : Box) (q : Chart) (N : ℕ) (t : ℝ) :=
  weighted b q (positive N) (fun α => b.mass (raw ε q N α)) t

private def shape (N n : ℕ) (J : ℝ) (w : Q) :=
  w.2.1.1^2 + Equivalence.sq w.2.1.2 +
    if n = N then Equivalence.sq w.2.1.2 / J else 0

private def material (J : ℝ) (w : Q) (p : ℝ) :=
  ‖w.1‖^2 + p^2 + J * StripNorm.state w

private theorem split_density (N n : ℕ) (J : ℝ) (w : Q) (p : ℝ) (ε : ℝ) :
    StripNorm.density N n J (scaled ε w) p = material J w p + ε^2 * shape N n J w := by
  have hsq : Equivalence.sq (ε • w.2.1.2) = ε^2 * Equivalence.sq w.2.1.2 := by
    simp only [Equivalence.sq,Pi.smul_apply,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
      Finset.mul_sum]
  simp only [StripNorm.density,StripNorm.base,scaled,
    show (ε • w.2.1).1 = ε * w.2.1.1 from rfl,
    show (ε • w.2.1).2 = ε • w.2.1.2 from rfl,hsq,
    material,StripNorm.state,shape]
  split <;> ring

theorem raw_bounds (hs : Smooth q x) (he : 0 < ε) (hu : ε ≤ 1)
    (N : ℕ) (α : Word) :
    raw ε q N α x ≤ Hierarchy.raw q N α x ∧
    ε^2 * Hierarchy.raw q N α x ≤ raw ε q N α x := by
  have hJ := hs.valid.positive.le
  let w := jet α (state q) x
  let p := jet α q.Φ x
  have hm : 0 ≤ material (q.J x) w p :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg hJ (StripNorm.state_nonneg _))
  have hg : 0 ≤ shape N α.length (q.J x) w := by
    refine add_nonneg (add_nonneg (sq_nonneg _) (Equivalence.sq_nonnegative _)) ?_
    split
    · exact div_nonneg (Equivalence.sq_nonnegative _) hJ
    · exact le_rfl
  have hh : Hierarchy.raw q N α x =
      material (q.J x) w p + shape N α.length (q.J x) w := by
    simpa only [scaled,one_smul,one_pow,one_mul] using
      split_density N α.length (q.J x) w p 1
  have h₂ : ε^2 ≤ 1 := pow_le_one₀ he.le hu
  rw [hh,raw,split_density,mul_add]
  exact ⟨add_le_add le_rfl (mul_le_of_le_one_left hg h₂),
    add_le_add (mul_le_of_le_one_left hm h₂) le_rfl⟩

theorem raw_cont (hs : Smooth q x) (ε : ℝ) (N : ℕ) (α : Word) :
    ContinuousAt (raw ε q N α) x := by
  have ha := (jet_smooth hs.packed α).continuousAt
  have hu : ContinuousAt (fun z => scaled ε (jet α (state q) z)) x :=
    ha.fst.prodMk ((continuousAt_const.smul ha.snd.fst).prodMk ha.snd.snd)
  have hp := (jet_smooth hs.graph α).continuousAt
  have hj : ContinuousAt q.J x := hs.frame.J.continuousAt
  have hk := hu.snd.fst.snd
  have hw := hu.snd.snd.snd
  have ck : ContinuousAt
      (fun z => Equivalence.sq (scaled ε (jet α (state q) z)).2.1.2) x := by
    simp only [Equivalence.sq,Fin.sum_univ_two]
    exact (((continuous_apply 0).continuousAt.comp hk).norm.pow 2).add
      (((continuous_apply 1).continuousAt.comp hk).norm.pow 2)
  have cw : ContinuousAt
      (fun z => Equivalence.sq (scaled ε (jet α (state q) z)).2.2.2) x := by
    simp only [Equivalence.sq,Fin.sum_univ_two]
    exact (((continuous_apply 0).continuousAt.comp hw).norm.pow 2).add
      (((continuous_apply 1).continuousAt.comp hw).norm.pow 2)
  refine (((((hu.fst.norm.pow 2).add (hp.pow 2)).add (hu.snd.fst.fst.pow 2)).add ck).add
    (hj.mul ((hu.snd.snd.fst.norm.pow 2).add cw))).add ?_
  by_cases he : α.length = N
  · simp only [he,if_true]
    exact ck.div hj hs.valid.positive.ne'
  · simp only [if_neg he]
    exact continuousAt_const

variable (h : Tube b q cut u r R D c₀)
include h

theorem raw_joint (ε : ℝ) (N : ℕ) (α : Word) : b.Joint (raw ε q N α) :=
  Box.Joint.of_at (fun s hs z hz => raw_cont (h.smooth s hs z hz) ε N α)

theorem direct_bounds (he : 0 < ε) (hu : ε ≤ 1)
    (N : ℕ) (ht : t ∈ Icc b.start b.stop) :
    direct ε b q N t ≤ Hierarchy.direct b q N t ∧
    ε^2 * Hierarchy.direct b q N t ≤ direct ε b q N t := by
  have hm (α : Word) : b.mass (raw ε q N α) t ≤ b.mass (Hierarchy.raw q N α) t ∧
      ε^2 * b.mass (Hierarchy.raw q N α) t ≤ b.mass (raw ε q N α) t := by
    have hf := raw_joint h ε N α
    have hg := Hierarchy.raw_joint h N α
    refine ⟨hf.mass_le hg (fun s hs z hz =>
      (raw_bounds (h.smooth s hs z hz) he hu N α).1) ht,?_⟩
    rw [← b.mass_const_mul]
    exact (hg.const_mul _).mass_le hf (fun s hs z hz =>
      (raw_bounds (h.smooth s hs z hz) he hu N α).2) ht
  unfold direct Hierarchy.direct weighted
  rw [Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum (fun α _ => mul_le_mul_of_nonneg_left (hm α).1
      (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le)
  apply Finset.sum_le_sum
  intro α _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hm α).2 (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le

end MHDFourCusp.MHD.PressureWord.SmallDensity
end
