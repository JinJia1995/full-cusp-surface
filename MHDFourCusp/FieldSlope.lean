import MHDFourCusp.FieldSecant
import MHDFourCusp.FieldSmooth

/-!
# The derivative of the unperturbed leading time difference in the field b
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {m : ℝ}

theorem denominator_continuous : Continuous denominator := by
  have hr : Continuous r := by unfold r; fun_prop
  have hs : Continuous slow :=
    (continuous_const.sub (continuous_const.div hr fun b => (r_pos b).ne')).sqrt
  have hf : Continuous fast := (continuous_const.add hr).sqrt
  have hf' : Continuous Hf :=
    (hf.mul (continuous_const.add (continuous_const.mul (hr.pow 2)))).div
      (continuous_const.mul ((continuous_const.add (hr.pow 2)).pow 2)) (fun x => by positivity)
  have hs' : Continuous Hs :=
    ((hs.mul (hr.pow 2)).mul (continuous_const.add (continuous_const.mul (hr.pow 2)))).div
      (continuous_const.mul ((continuous_const.add (hr.pow 2)).pow 2)) (fun x => by positivity)
  unfold denominator
  fun_prop

theorem coefficient_continuous (hm : 0 < m) :
    ContinuousOn (fun b => coefficient b m) fields := by
  have h : Continuous factor := by unfold factor; fun_prop
  exact h.continuousOn.div (continuous_const.mul denominator_continuous).continuousOn
    (fun _ hb => (mul_pos hm (denominator_pos hb)).ne')

theorem denominator_smooth : ContDiffAt ℝ ∞ denominator b₀ := by
  have hw (i : Family) : ContDiffAt ℝ ∞ (fun b => weight b i) b₀ := by
    obtain ⟨f,hf,hb,e⟩ := critical_coordinate
    apply (weight_parameter hf hb i).contDiffAt.congr_of_eventuallyEq
    filter_upwards [e] with x hx
    rw [hx,id_eq]
  have hf : ContDiffAt ℝ ∞ Hf b₀ := by
    simpa only [weight_fast _ (rfl : Family.rightFast.branch = 1)] using hw .rightFast
  have hs : ContDiffAt ℝ ∞ Hs b₀ := by
    simpa only [weight_slow _ (rfl : Family.rightSlow.branch = -1)] using hw .rightSlow
  have ht : ContDiff ℝ ∞ (fun b : ℝ => Real.sqrt (b^4+4)) :=
    ((contDiff_id.pow 4).add contDiff_const).sqrt (fun b => by positivity)
  exact (((contDiffAt_const.mul (ht.contDiffAt.pow 3)).mul hf).mul hs).mul (hf.add hs)

theorem coefficient_smooth (hm : 0 < m) :
    ContDiffAt ℝ ∞ (fun b => coefficient b m) b₀ := by
  have h : ContDiff ℝ ∞ factor := by unfold factor; fun_prop
  exact h.contDiffAt.div (contDiffAt_const.mul denominator_smooth)
    (mul_pos hm (denominator_pos critical_mem)).ne'

theorem difference_derivative (hm : 0 < m) :
    HasDerivAt (fun b => difference b m) (coefficient b₀ m) b₀ := by
  simp_rw [difference_eq]
  have e := ((hasDerivAt_id' b₀).sub_const b₀).mul
    ((coefficient_smooth hm).differentiableAt (by simp)).hasDerivAt
  simpa only [sub_self,one_mul,zero_mul,add_zero] using e

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.denominator_continuous
#print axioms MHDFourCusp.MHD.General.SingleBump.coefficient_continuous
#print axioms MHDFourCusp.MHD.General.SingleBump.denominator_smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.coefficient_smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.difference_derivative
