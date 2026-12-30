import MHDFourCusp.FieldWeights
import MHDFourCusp.FieldCritical

/-!
# The signed difference of the squared compression weights
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

private theorem numerator (u : ℝ) (hu : 0 < u) :
    (1+u)*(8+9*u^2)^2 - (1-1/u)*u^4*(9+8*u^2)^2 =
      -(u^3*(1+u^2))*polynomial (u-1/u) := by
  unfold polynomial
  field_simp
  ring

private theorem cancel_factor (u z : ℝ) (hu : 0 < u) :
    (-(u^3*(1+u^2))*z) / (12*(1+u^2)^2)^2 = -z / (144*(u+1/u)^3) := by
  have h : 0 < 1 + u^2 := by positivity
  have h' : 0 < u + 1/u := by positivity
  field_simp
  ring

/-- Formula (8.10), without squaring an inequality or dividing by the rate gap. -/
theorem weight_difference (hb : b ∈ fields) :
    Hf b ^ 2 - Hs b ^ 2 = -polynomial (b^2)/(144*Real.sqrt (b^4+4)^3) := by
  rw [Hf,Hs,div_pow,div_pow,← sub_div,mul_pow,mul_pow,mul_pow,fast_sq,
    slow_sq hb,← pow_mul, show (2:ℕ)*2 = 4 by rfl,numerator _ (r_pos b),
    cancel_factor _ _ (r_pos b),r_add hb,r_sub hb]

/-- Positive denominator in the time comparison. -/
def denominator (b : ℝ) := 144*Real.sqrt (b^4+4)^3*Hf b*Hs b*(Hf b + Hs b)

theorem denominator_pos (hb : b ∈ fields) : 0 < denominator b := by
  have hf := Hf_pos hb
  have hs := Hs_pos hb
  unfold denominator
  positivity

theorem time_difference (hb : b ∈ fields) {m : ℝ} (hm : 0 < m) :
    1/(m*Hf b)-1/(m*Hs b) = polynomial (b^2)/(m*denominator b) := by
  have hf := Hf_pos hb
  have hs := Hs_pos hb
  have h := weight_difference hb
  have hp : 0 < 144*Real.sqrt (b^4+4)^3 := by positivity
  have e := (eq_div_iff hp.ne').mp h
  rw [← neg_eq_iff_eq_neg.mpr e,denominator]
  field_simp
  ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.weight_difference
#print axioms MHDFourCusp.MHD.General.SingleBump.denominator_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.time_difference
