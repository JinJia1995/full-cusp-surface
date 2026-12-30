import MHDFourCusp.GeneralPhysicalRay

/-!
# One additional power of the amplitude places any fixed compatible test in the open ball
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace
variable {N : ℕ} {D : ℝ}
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

theorem power_mem_ball (Z : H N) (P : ℕ) {ε : ℝ}
    (he : 0 < ε) (hsmall : ε < 1/(‖Z‖+1)) :
    ε^(P+1) • Z ∈ Metric.ball (0 : H N) (ε^P) := by
  have pos : 0 < ‖Z‖+1 := by positivity
  have h : ε * ‖Z‖ < 1 :=
    (mul_lt_mul_of_pos_left (lt_add_one _) he).trans ((lt_div_iff₀ pos).mp hsmall)
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos he _),
    pow_succ,mul_assoc]
  exact mul_lt_of_lt_one_right (pow_pos he P) h

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.power_mem_ball
