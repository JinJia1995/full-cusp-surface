import MHDFourCusp.FieldSigns

/-!
# A positive first displacement under the one-sided variation test
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MeasureTheory
variable {V : ℝ → ℝ} {q b δ : ℝ}

theorem Shape.small_variation (h : Shape V q) (hv : ∀ x, 0 ≤ V x)
    (ht : tail V q ≤ 396/100 * V q) :
    sigma V q b₀ / commonTime V q ≤ -(204/100000) * V q := by
  linarith only [h.obstruction (hv q),ht]

theorem Shape.negative (h : Shape V q) (hv : ∀ x, 0 ≤ V x)
    (ht : tail V q ≤ 396/100 * V q) : sigma V q b₀ < 0 := by
  have e := (h.small_variation hv ht).trans_lt
    (mul_neg_of_neg_of_pos (by norm_num) (h.height hv))
  simpa only [zero_mul] using (div_lt_iff₀ h.time_positive).mp e

theorem Shape.ν_pos (h : Shape V q) (hv : ∀ x, 0 ≤ V x)
    (ht : tail V q ≤ 396/100 * V q) : 0 < ν V q :=
  div_pos (neg_pos.mpr (h.negative hv ht)) (coefficient_pos critical_mem h.amplitude)

theorem Shape.decreasing_tail (h : Shape V q) (hv : ∀ x, 0 ≤ V x)
    (hs : ∀ x ∈ Ioi q, deriv V x ≤ 0) :
    sigma V q b₀ / commonTime V q ≤ -(1189/1000)*V q := by
  linarith only [h.obstruction (hv q),h.tail_eq hs]

theorem bump_nonnegative (x : ℝ) : 0 ≤ Bump.ψ x := by
  rcases lt_or_ge |x| 1 with lt|ge
  · exact (Bump.positive lt).le
  · exact le_of_eq (Bump.outside ge).symm

theorem bump_falling (x : ℝ) (hx : x ∈ Ioi Bump.q) : deriv Bump.ψ x ≤ 0 := by
  have pos := Bump.q_pos.trans hx
  rw [Bump.slope_eq]
  exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) pos.le) (sq_nonneg _)) (bump_nonnegative x)

theorem bump_tail : tail Bump.ψ Bump.q = Bump.ψ Bump.q := bump.tail_eq bump_falling

theorem bump_test : tail Bump.ψ Bump.q ≤ 396/100 * Bump.ψ Bump.q := by
  rw [bump_tail]
  linarith only [bump_nonnegative Bump.q]

theorem bump_displacement : 0 < ν Bump.ψ Bump.q :=
  bump.ν_pos bump_nonnegative bump_test

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.small_variation
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.negative
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.ν_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.decreasing_tail
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_nonnegative
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_falling
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_tail
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_test
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_displacement
