import MHDFourCusp.FieldMonotone

/-!
# A monotone factor after changing variables in the crossing integral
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

def sample (l x : ℝ) := q+l*(x-q)
def integrand (l x : ℝ) := heightSlope x * heightSlope (sample l x)

theorem integrand_cont (l : ℝ) : Continuous (integrand l) :=
  height_cont.mul (height_cont.comp (continuous_const.add
    (continuous_const.mul (continuous_id.sub continuous_const))))

theorem sample_order {l : ℝ} (hl : l ∈ Icc (-1:ℝ) 1) :
    AntitoneOn (fun x => heightSlope (sample l x)) (Icc q 1) := by
  intro x hx y hy hxy
  rcases le_total 0 l with pos|neg
  · have sub {u : ℝ} (hu : u ∈ Icc q 1) : sample l u ∈ Icc q 1 := by
      have h := sub_nonneg.mpr hu.1
      exact ⟨le_add_of_nonneg_right (mul_nonneg pos h),
        by unfold sample; linarith only [mul_le_mul_of_nonneg_right hl.2 h,hu.2]⟩
    exact height_right (sub hx) (sub hy)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hxy _) pos))
  · have sub {u : ℝ} (hu : u ∈ Icc q 1) : sample l u ∈ Icc 0 q := by
      have h := sub_nonneg.mpr hu.1
      exact ⟨by unfold sample; linarith only [mul_le_mul_of_nonneg_right hl.1 h,hu.2,q_half],
        add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg neg h)⟩
    exact height_left (sub hy) (sub hx)
      (add_le_add le_rfl (mul_le_mul_of_nonpos_left (sub_le_sub_right hxy _) neg))

theorem height_integral (a b : ℝ) :
    (∫ x in a..b, heightSlope x) = ψ a - ψ b := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := b) (fun x _ => (Bump.smooth.differentiable (by simp) x).hasDerivAt)
    (bump.slope_continuous.intervalIntegrable _ _)
  rw [show heightSlope = fun x => -deriv ψ x from rfl,intervalIntegral.integral_neg,h,neg_sub]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.integrand_cont
#print axioms MHDFourCusp.MHD.General.SingleBump.sample_order
#print axioms MHDFourCusp.MHD.General.SingleBump.height_integral
