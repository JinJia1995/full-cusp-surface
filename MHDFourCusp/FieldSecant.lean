import MHDFourCusp.FieldComparison

/-!
# A nonsingular quotient of the leading gap at the critical field
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

/-- The cubic divided difference in d, multiplied by b+b₀. -/
def factor (b : ℝ) := (b+b₀) *
  (64*(b^4+b^2*d₀+d₀^2)-64*(b^2+d₀)+272)

/-- The quotient of the leading time difference by b-b₀, extended to b₀. -/
def coefficient (b m : ℝ) := factor b / (m*denominator b)

variable {b m : ℝ}

theorem factor_mul (b : ℝ) : (b-b₀)*factor b = polynomial (b^2) := by
  have e : (b-b₀)*(b+b₀) = b^2-d₀ := by rw [← critical_sq]; ring
  calc
    _ = polynomial (b^2) - polynomial d₀ := by rw [factor,← mul_assoc,e]; unfold polynomial; ring
    _ = _ := by rw [root_zero,sub_zero]

theorem factor_lower (hb : b ∈ fields) : 500 ≤ factor b := by
  have e : 250 ≤ 64*(b^4+b^2*d₀+d₀^2)-64*(b^2+d₀)+272 := by
    linarith only [sq_nonneg (b^2-d₀),sq_nonneg (b^2+d₀-2/3)]
  exact (show (500:ℝ) = 2*250 by norm_num).trans_le
    (mul_le_mul (by linarith only [hb.1,critical_mem.1]) e (by norm_num)
      (by linarith only [hb.1,critical_mem.1]))

theorem factor_center :
    factor b₀ = 2*b₀*(192*d₀^2-128*d₀+272) := by
  rw [factor,show b₀^4 = (b₀^2)^2 by ring,critical_sq]
  ring

theorem difference_eq (b m : ℝ) : difference b m = (b-b₀)*coefficient b m := by
  rw [difference,coefficient,← mul_div_assoc,factor_mul]

theorem coefficient_lower (hb : b ∈ fields) (hm : 0 < m) :
    1/(16*m) ≤ coefficient b m := by
  have hd := denominator_pos hb
  rw [coefficient,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (factor_lower hb) hm.le,
    mul_le_mul_of_nonneg_left (denominator_bound hb) hm.le]

theorem coefficient_pos (hb : b ∈ fields) (hm : 0 < m) :
    0 < coefficient b m :=
  lt_of_lt_of_le (by positivity) (coefficient_lower hb hm)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.factor_mul
#print axioms MHDFourCusp.MHD.General.SingleBump.factor_lower
#print axioms MHDFourCusp.MHD.General.SingleBump.factor_center
#print axioms MHDFourCusp.MHD.General.SingleBump.difference_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.coefficient_lower
#print axioms MHDFourCusp.MHD.General.SingleBump.coefficient_pos
