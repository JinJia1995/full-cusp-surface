import MHDFourCusp.FieldRemoteSquare

/-!
# A lower bound for the integral of the squared slope on the full line
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

namespace Remote
open Bump (ψ q)

open MeasureTheory

/-- Integrate the square after subtracting the mean slope. -/
theorem unit_interval {a b : ℝ} (h : b-a = 1) :
    (ψ b-ψ a)^2 ≤ ∫ x in a..b, deriv ψ x ^ 2 := by
  let c := ψ b-ψ a
  have hs := bump.slope_continuous
  have hm : (∫ x in a..b, deriv ψ x) = c :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (Bump.smooth.differentiable (by simp) x).hasDerivAt)
      (hs.intervalIntegrable _ _)
  have ht : 0 ≤ ∫ x in a..b, (deriv ψ x ^ 2 - (2*c)*deriv ψ x) + c^2 := by
    apply intervalIntegral.integral_nonneg (by linarith only [h])
    intro x _
    nlinarith only [sq_nonneg (deriv ψ x-c)]
  have hc : Continuous (fun x => (2*c)*deriv ψ x) := continuous_const.mul hs
  have hk : Continuous (fun _ : ℝ => c^2) := continuous_const
  rw [intervalIntegral.integral_add (((hs.pow 2).sub hc).intervalIntegrable a b)
    (hk.intervalIntegrable a b),
    intervalIntegral.integral_sub ((hs.pow 2).intervalIntegrable a b)
      (hc.intervalIntegrable a b),intervalIntegral.integral_const_mul,hm,
    intervalIntegral.integral_const,h,one_smul] at ht
  change c^2 ≤ _
  linarith only [ht]

theorem energy_interval : (∫ x in (-1:ℝ)..1, deriv ψ x ^ 2) = energy := by
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
  have e : 1 ≤ |x| := le_of_not_gt fun h => hx ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  rw [Bump.slope_eq,Bump.outside e,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem energy_lower : 2*ψ 0 ^ 2 ≤ energy := by
  have h := bump.slope_continuous.pow 2
  have a := unit_interval (a := -1) (b := 0) (by norm_num)
  have b := unit_interval (a := 0) (b := 1) (by norm_num)
  rw [Bump.outside (by norm_num : 1 ≤ |(-1:ℝ)|),sub_zero] at a
  rw [Bump.outside (by norm_num : 1 ≤ |(1:ℝ)|),zero_sub,neg_sq] at b
  rw [← energy_interval,← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (-1) 0) (h.intervalIntegrable 0 1),two_mul]
  exact add_le_add a b

theorem energy_strict : 2/9 < energy := by
  have e : 1/3 < ψ 0 := by
    rw [Bump.inside (by norm_num),zero_pow (by decide : (2:ℕ) ≠ 0),
      sub_zero,div_one,Real.exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos _) (by linarith only [Real.exp_one_lt_d9])
  apply lt_of_lt_of_le _ energy_lower
  nlinarith only [e,sq_nonneg (ψ 0-1/3)]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.unit_interval
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.energy_interval
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.energy_lower
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.energy_strict
