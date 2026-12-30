import MHDFourCusp.FieldRemoteProduct

/-!
# Integration of the additional square of a slope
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

def energy := ∫ x : ℝ, deriv ψ x ^ 2

theorem sq_zero {u : ℝ} (h : width ≤ |u-offset|) : extra u = 0 := by
  change slope width offset u ^ 2 = 0
  rw [(copy_zero width_pos h).2,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem extra_integrable : Integrable extra volume := by
  have hc : Continuous extra :=
    (bump.slope_continuous.comp ((continuous_id.sub continuous_const).div_const _)).pow 2
  refine hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (0:ℝ)) (b := 1)) ?_)
  intro u h
  have e := lt_of_not_ge (fun g => h (sq_zero g) : ¬width ≤ |u-offset|)
  rw [abs_lt,width,offset] at e
  constructor <;> linarith only [e]

theorem extra_eq : (∫ u in Ioi (0:ℝ), extra u) = width * energy := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · unfold extra
    rw [integral_sub_right_eq_self (μ := volume) (fun u => deriv ψ (u/width)^2) offset,
      Measure.integral_comp_div (fun x => deriv ψ x ^ 2) width,
      abs_of_pos width_pos,smul_eq_mul,energy]
  · intro u hu
    apply sq_zero
    have h := not_lt.mp (show ¬0 < u from hu)
    exact le_trans (by unfold width offset; linarith only [h]) (neg_le_abs _)

theorem initial_integrable (r : ℝ) : Integrable (initial r) volume := by
  have h : Continuous (initial r) := by
    unfold initial slope
    apply Continuous.mul <;> apply bump.slope_continuous.comp' <;> fun_prop
  refine h.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-1:ℝ)) (b := 1)) ?_)
  intro u hu
  have e : |point+u| < 1/1000 := by
    by_contra! g
    exact hu (by rw [initial,(core_zero g).2,zero_mul])
  rw [abs_lt] at e
  constructor <;> linarith only [e,point_range.1,point_range.2]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.sq_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.extra_integrable
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.extra_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.initial_integrable
