import MHDFourCusp.FieldRescale

/-!
# Order outside the quadratic uncertainty interval
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {u v a m ε x y W : ℝ}

theorem recover_gap (hm : 0 < m) (he : 0 < ε) (hx : 0 < x)
    (ha : 1/(16*m) ≤ a) (h : x/2 < ε*(u-v)/a) :
    x/(32*m*ε) < u-v := by
  have hp : 0 < a := lt_of_lt_of_le (by positivity) ha
  rw [div_le_iff₀ (by positivity)] at ha
  rw [lt_div_iff₀ hp] at h
  rw [div_lt_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right ha hx.le, mul_lt_mul_of_pos_right h hm]

/-- The factor four absorbs the uniform remainder and the term
proportional to the distance from the moving center. -/
theorem above (hw : 0 < W) (h : |y-x| ≤ W*ε^2+|x|/4) (hx : 4*W*ε^2 < x) :
    0 < x ∧ x/2 < y := by
  have hp := (show 0 ≤ 4*W*ε^2 by positivity).trans_lt hx
  rw [abs_of_pos hp] at h
  exact ⟨hp,by linarith only [(abs_le.mp h).1,hx]⟩

theorem both_sides (hm : 0 < m) (he : 0 < ε) (hw : 0 < W)
    (ha : 1/(16*m) ≤ a) (h : |ε*(u-v)/a-x| ≤ W*ε^2+|x|/4) :
    (4*W*ε^2 < -x → (-x)/(32*m*ε) < v-u) ∧
    (4*W*ε^2 < x → x/(32*m*ε) < u-v) := by
  constructor
  · intro hx
    have aux : |ε*(v-u)/a- -x| ≤ W*ε^2+|-x|/4 := by
      rw [← neg_sub u v, mul_neg, neg_div, neg_sub_neg, abs_sub_comm, abs_neg]
      exact h
    obtain ⟨pos,lt⟩ := above hw aux hx
    exact recover_gap hm he pos ha lt
  · intro hx
    obtain ⟨pos,lt⟩ := above hw h hx
    exact recover_gap hm he pos ha lt

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.recover_gap
#print axioms MHDFourCusp.MHD.General.SingleBump.above
#print axioms MHDFourCusp.MHD.General.SingleBump.both_sides
