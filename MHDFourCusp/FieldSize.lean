import MHDFourCusp.FieldIdentity

/-!
# A quantitative lower bound for the leading time gap
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

theorem Hf_lt_one (hb : b ∈ fields) : Hf b < 1 := by
  have ht : 1 < r b := lt_trans (by norm_num) (r_bounds hb).1
  have hu : fast b < 2 := lt_trans (fast_bounds hb).2 (by norm_num)
  rw [Hf,div_lt_iff₀ (by positivity)]
  have e := mul_lt_mul_of_pos_right hu (show 0 < 8+9*r b^2 by positivity)
  have h : 1 < r b ^ 2 := by nlinarith only [ht]
  linarith only [e,h,sq_nonneg (r b^2)]

theorem Hs_lt_one (hb : b ∈ fields) : Hs b < 1 := by
  have hu : slow b < 1 := lt_trans (slow_bounds hb).2 (by norm_num)
  rw [Hs,div_lt_iff₀ (by positivity)]
  have hr := r_pos b
  have e := mul_lt_mul_of_pos_right hu (show 0 < r b^2*(9+8*r b^2) by positivity)
  linarith only [e,sq_nonneg (r b),sq_nonneg (r b^2)]

theorem denominator_bound (hb : b ∈ fields) : denominator b ≤ 8000 := by
  have hf := Hf_pos hb
  have hs := Hs_pos hb
  have h : Real.sqrt (b^4+4) < 3 := by
    rw [Real.sqrt_lt (by positivity) (by norm_num),show b^4 = (b^2)^2 by ring]
    linarith only [pow_le_pow_left₀ (sq_nonneg _) (mem_fields.mp hb).2.2 2]
  have hu := Hf_lt_one hb
  have hv := Hs_lt_one hb
  have ha : Hf b + Hs b ≤ 2 := by linarith only [hu,hv]
  calc
    _ ≤ 144*(3:ℝ)^3*1*1*2 := by unfold denominator; gcongr
    _ ≤ _ := by norm_num

theorem fast_before (hb : b ∈ fields) (h : b ≤ b₀) {m : ℝ} (hm : 0 < m) :
    (b₀-b)/(16*m) ≤ 1/(m*Hs b)-1/(m*Hf b) := by
  have e := field_gap hb critical_mem h
  rw [critical_sq,root_zero,zero_sub] at e
  have hp := denominator_pos hb
  rw [← neg_sub (1/(m*Hf b)),time_difference hb hm,← neg_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (denominator_bound hb)
    (mul_nonneg (sub_nonneg.mpr h) hm.le)
  linarith only [hu,mul_le_mul_of_nonneg_right e hm.le]

theorem slow_before (hb : b ∈ fields) (h : b₀ ≤ b) {m : ℝ} (hm : 0 < m) :
    (b-b₀)/(16*m) ≤ 1/(m*Hf b)-1/(m*Hs b) := by
  have e := field_gap critical_mem hb h
  rw [critical_sq,root_zero,sub_zero] at e
  have hp := denominator_pos hb
  rw [time_difference hb hm,div_le_div_iff₀ (by positivity) (by positivity)]
  have hu := mul_le_mul_of_nonneg_left (denominator_bound hb)
    (mul_nonneg (sub_nonneg.mpr h) hm.le)
  linarith only [hu,mul_le_mul_of_nonneg_right e hm.le]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Hf_lt_one
#print axioms MHDFourCusp.MHD.General.SingleBump.Hs_lt_one
#print axioms MHDFourCusp.MHD.General.SingleBump.denominator_bound
#print axioms MHDFourCusp.MHD.General.SingleBump.fast_before
#print axioms MHDFourCusp.MHD.General.SingleBump.slow_before
