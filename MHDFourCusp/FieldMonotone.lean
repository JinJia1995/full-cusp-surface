import MHDFourCusp.FieldBumpValues
import MHDFourCusp.FieldPositive

/-!
# Monotonicity of the two factors on the bump tail
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory

theorem q_half : 1/2 < q := by linarith only [q_tight.1]

theorem height_cont : Continuous heightSlope := bump.slope_continuous.neg

theorem height_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ heightSlope x := by
  rw [heightSlope_eq]
  have he := bump_nonnegative x
  positivity

theorem height_zero {x : ℝ} (h : 1 ≤ x) : heightSlope x = 0 := by
  rw [heightSlope_eq,Bump.outside (h.trans (le_abs_self _)),mul_zero]

theorem height_left : MonotoneOn heightSlope (Icc 0 q) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) height_cont.continuousOn
  · exact ((contDiff_infty_iff_deriv.mp Bump.smooth).2.neg.differentiable
      (by simp)).differentiableOn
  intro x hx
  rw [interior_Icc,mem_Ioo] at hx
  have hi : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2.trans Bump.q_lt_one
  unfold heightSlope
  rw [(Bump.curvature hi).neg.deriv]
  have hn : 6*x^4-2 ≤ 0 := by
    linarith only [pow_le_pow_left₀ hx.1.le hx.2.le 4,Bump.q_fourth]
  exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg hn (by positivity)) (bump_nonnegative _))

theorem height_right : AntitoneOn heightSlope (Icc q 1) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) height_cont.continuousOn
  · exact ((contDiff_infty_iff_deriv.mp Bump.smooth).2.neg.differentiable
      (by simp)).differentiableOn
  intro x hx
  rw [interior_Icc,mem_Ioo] at hx
  have hi : |x| < 1 := by rw [abs_of_pos (Bump.q_pos.trans hx.1)]; exact hx.2
  unfold heightSlope
  rw [(Bump.curvature hi).neg.deriv]
  have hn : 0 ≤ 6*x^4-2 := by
    linarith only [pow_le_pow_left₀ Bump.q_pos.le hx.1.le 4,Bump.q_fourth]
  exact neg_nonpos.mpr (mul_nonneg (div_nonneg hn (by positivity)) (bump_nonnegative _))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.q_half
#print axioms MHDFourCusp.MHD.General.SingleBump.height_cont
#print axioms MHDFourCusp.MHD.General.SingleBump.height_nonneg
#print axioms MHDFourCusp.MHD.General.SingleBump.height_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.height_left
#print axioms MHDFourCusp.MHD.General.SingleBump.height_right
