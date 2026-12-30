import MHDFourCusp.SourceSquareNoLabel
import MHDFourCusp.SmallDensity
import MHDFourCusp.RecoveryProductSquares

/-! Keep the fine/rough source-square constants in unit amplitude while
the equation is still evaluated on the original pressure chart. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box)
open Top (Tube)

def SourceOn (b : Box) (q : Chart) (M L : ℝ) : Prop :=
  b.On (fun x => TopTest.Jet.SourceBounds (Top.c q x) M ∧
    ∀ v, Equivalence.Compare L (Top.A q x v v) (‖v‖^2))

private theorem source_scaleCoeff {c : SmallFrozen.Coeff} {δ M ε : ℝ}
    (h : Equivalence.Bounds c δ M) (he : 0 < ε) (hu : ε ≤ 1) :
    TopTest.Jet.SourceBounds (SmallFrozen.scaleCoeff ε c) M := by
  have hsmall : ε^2 ≤ 1 := pow_le_one₀ he.le hu
  refine ⟨h.one,h.normal,h.transverse,?_,?_⟩
  · change ‖ε • c.R‖^2 ≤ M
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hsmall).trans h.polar
  · change ‖ε • c.V‖^2 ≤ M
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he, mul_pow]
    exact (mul_le_of_le_one_left (sq_nonneg _) hsmall).trans h.slope

set_option maxHeartbeats 1600000 in
theorem source_bounds_units {q : Chart} {b : Box} {e : Eigen}
    {K : Set Q} {M L ε : ℝ}
    (test : StripNorm.UniformTest (symbols e) Top.form K M L)
    (heq : q.e = e.scaled ε) (he : 0 < ε) (hu : ε ≤ 1)
    (hk : b.On (fun x => LowerMatrix.normalized ε (state q x) ∈ K))
    (hj : b.On (fun x => 0 ≤ q.J x ∧ q.J x ≤ 1)) :
    SourceOn b q M L := by
  obtain ⟨δ, _, hh⟩ := test.estimates
  intro t ht z hz
  let x := PressureEnergy.event t z
  let y := LowerMatrix.normalized ε (state q x)
  let c := (symbols e).coeff y
  have hmem : y ∈ K := hk t ht z hz
  have hc : Top.c q x = SmallFrozen.scaleCoeff ε c :=
    SmallDensity.chart_coeff he.ne' heq (test.regular _ hmem)
  obtain ⟨hl,hr⟩ := hj t ht z hz
  have hJ : 0 ≤ c.J := hl
  have hJ' : c.J ≤ 1 := hr
  obtain ⟨h,_⟩ := hh y hmem hJ hJ'
  constructor
  · change TopTest.Jet.SourceBounds (Top.c q x) M
    rw [hc]
    exact source_scaleCoeff h he hu
  · change ∀ v, Equivalence.Compare L (Top.A q x v v) (‖v‖^2)
    exact test.form y hmem


variable {q : Chart} {x : Point} {α : Word} {M L : ℝ}

theorem fine_estimate_units (h : Smooth q x)
    (he : TopTest.Jet.SourceBounds (Top.c q x) M)
    (hf : ∀ v, Equivalence.Compare L (Top.A q x v v) (‖v‖^2)) (hn : 2 ≤ α.length) :
    Top.fineSq q α x ≤ fineFactor M L * (reducedSq q α x + hitSq q α x) := by
  let j := h.tested hn 1
  change TopTest.Jet.SourceBounds j.c M at he
  change ∀ v, Equivalence.Compare L (j.A v v) (‖v‖^2) at hf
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
  refine (j.fine_square_source he hf).trans
    ((mul_le_mul_of_nonneg_left hr (TopTest.Jet.fineCost_nonneg _ _ _)).trans_eq ?_)
  unfold fineFactor
  ring

namespace Product

theorem rough_le_source {q : Chart} {x : Point} {α : Word} {M L : ℝ}
    (h : Smooth q x) (he : TopTest.Jet.SourceBounds (Top.c q x) M)
    (hf : ∀ v, Equivalence.Compare L (Top.A q x v v) (‖v‖^2)) (hj : q.J x ≤ 1) (hn : 2 ≤ α.length) :
    Top.roughSq q α x ≤ TopTest.Jet.roughCost (Fin 2) M L * Hierarchy.sourceSq q α x := by
  let j := h.tested hn 1
  change TopTest.Jet.SourceBounds j.c M at he
  change ∀ v, Equivalence.Compare L (j.A v v) (‖v‖^2) at hf
  have hh' := (j.rough_square_source he hf).trans (mul_le_mul_of_nonneg_left (rough_rows j)
    (TopTest.Jet.roughCost_nonneg _ _ _))
  exact (mul_le_of_le_one_left (j.square_nonneg _ _) hj).trans hh'

end Product


variable {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
variable (h : Tube b q cut u r R D c₀)
include h

theorem fine_mass_units (s : SourceOn b q M L) (ht : t ∈ Icc b.start b.stop) (hn : 2 ≤ α.length) :
    b.mass (Top.fineSq q α) t ≤
      fineFactor M L * (b.mass (reducedSq q α) t + b.mass (hitSq q α) t) := by
  have hr := reduced_joint h.toStrip α
  have hh := hits_joint h.toStrip α
  rw [← hr.mass_add hh ht, ← b.mass_const_mul]
  exact (h.fine_joint α).mass_le ((hr.add hh).const_mul _)
    (fun s' ha z hz => fine_estimate_units (h.smooth s' ha z hz)
      (s s' ha z hz).1 (s s' ha z hz).2 hn) ht


end MHDFourCusp.MHD.PressureWord.Recovery
end

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.source_bounds_units
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.fine_mass_units
