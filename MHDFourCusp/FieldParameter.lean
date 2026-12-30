import MHDFourCusp.FieldCritical
import MHDFourCusp.GeneralCoefficients

/-!
# A smooth field coordinate and smooth evaluation at rest
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

theorem critical_interior : fields ∈ 𝓝 b₀ := by
  have h₁ : 1 < b₀ := by linarith only [critical_bounds.1]
  have h₂ : b₀ < Real.sqrt (21/20) := by
    rw [Real.lt_sqrt (by linarith only [h₁]),critical_sq]
    linarith only [root_bounds.2]
  exact Icc_mem_nhds h₁ h₂

/-- An auxiliary coordinate ranging entirely inside the prescribed
interval, equal to the field in a neighborhood of b₀. -/
theorem critical_coordinate :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ fields) ∧ f =ᶠ[𝓝 b₀] id := by
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp critical_interior
  let φ : ContDiffBump b₀ := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => b₀ + φ x*(x-b₀),
    contDiff_const.add (φ.contDiff.mul (contDiff_id.sub contDiff_const)),?_,?_⟩
  · intro x
    change b₀ + φ x*(x-b₀) ∈ fields
    by_cases hx : dist x b₀ < r
    · apply inside
      rw [Metric.mem_ball,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg φ.nonneg]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) φ.le_one)
        (by rwa [Real.dist_eq] at hx)
    · rw [φ.zero_of_le_dist (le_of_not_gt hx),zero_mul,add_zero]
      exact critical_mem
  · filter_upwards [Metric.closedBall_mem_nhds b₀ φ.rIn_pos] with x hx
    change b₀ + φ x*(x-b₀) = x
    rw [φ.one_of_mem_closedBall hx,one_mul,add_sub_cancel]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → ℝ}

theorem rest_parameter (hf : ContDiff ℝ ∞ f) (hb : ∀ x, f x ∈ fields)
    {H : State → F} (hH : ∀ {U}, U ∈ oblique → ContDiffAt ℝ ∞ H U) :
    ContDiff ℝ ∞ fun x => H (background (f x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (hH (background_oblique (hb x))).comp x
    ((background_smooth.comp hf).contDiffAt)

theorem speed_parameter (hf : ContDiff ℝ ∞ f) (hb : ∀ x, f x ∈ fields)
    (i : Family) : ContDiff ℝ ∞ fun x => c (f x) i :=
  rest_parameter hf hb (eigenvalue_smooth i)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.critical_interior
#print axioms MHDFourCusp.MHD.General.SingleBump.critical_coordinate
#print axioms MHDFourCusp.MHD.General.SingleBump.rest_parameter
#print axioms MHDFourCusp.MHD.General.SingleBump.speed_parameter
