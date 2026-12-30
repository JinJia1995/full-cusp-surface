import MHDFourCusp.FieldDisplacement

/-!
# Normalizing the time error by the positive coefficient of the field gap
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b ε K u v m a L y η z : ℝ}

theorem Shape.normalized (h : Shape V q) (hb : b ∈ fields)
    (i j : Family) (hi : i.branch = 1) (hj : j.branch = -1)
    (g : GapEstimate b (strength V q) ε K (shift b V q i) (shift b V q j) u v)
    (hk : 0 < K) :
    |ε*(u-v)/coefficient b (strength V q) - (b-b₀-ε*displacement V q b)| ≤
      16*strength V q*K*ε^2 := by
  have hm := h.amplitude
  have hp := coefficient_pos hb hm
  have hh := g.second
  rw [h.shift_fast hb hi,h.shift_slow hb hj,difference_eq] at hh
  have e : ε*(u-v)/coefficient b (strength V q) - (b-b₀-ε*displacement V q b) =
      (ε*(u-v)-((b-b₀)*coefficient b (strength V q)+ε*sigma V q b)) /
        coefficient b (strength V q) := by
    rw [displacement]
    field_simp
  have le := (div_le_iff₀ (by positivity : 0 < 16*strength V q)).mp
    (coefficient_lower hb hm)
  rw [e,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact hh.trans (by linarith only [mul_le_mul_of_nonneg_right le (show 0 ≤ K*ε^2 by positivity)])

/-- Move the field-dependent correction z to the fixed coefficient η.
The distance term can be absorbed on either side of the transition. -/
theorem recenter (he : 0 < ε) (hl : 0 < L) (hs : ε*L ≤ 1/4)
    (bound : |z-η| ≤ L*|b-b₀|)
    (error : |y-(b-b₀-ε*z)| ≤ 16*m*K*ε^2) :
    |y-(b-(b₀+η*ε))| ≤ (16*m*K+L*|η|)*ε^2+|b-(b₀+η*ε)|/4 := by
  have aux := abs_sub_le b (b₀+η*ε) b₀
  rw [add_sub_cancel_left,abs_mul,abs_of_pos he] at aux
  have e := abs_sub_le y (b-b₀-ε*z) (b-(b₀+η*ε))
  have eq : b-b₀-ε*z-(b-(b₀+η*ε)) = -(ε*(z-η)) := by ring
  rw [eq,abs_neg,abs_mul,abs_of_pos he] at e
  linarith only [e,error,mul_le_mul_of_nonneg_left bound he.le,
    mul_le_mul_of_nonneg_left aux (mul_pos he hl).le,
    mul_le_mul_of_nonneg_right hs (abs_nonneg (b-(b₀+η*ε)))]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.normalized
#print axioms MHDFourCusp.MHD.General.SingleBump.recenter
