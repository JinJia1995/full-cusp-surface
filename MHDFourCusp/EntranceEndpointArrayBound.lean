import MHDFourCusp.EntranceOperator
import MHDFourCusp.TiltedFixedArray

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

/-- The physical first-array change costs only the prescribed
clock slopes and its inverse lapse. -/
theorem physicalTiltedArrayCLM_norm (g : ℝ) (a : Fin 2 → ℝ) :
    ‖physicalTiltedArrayCLM g a‖ ≤ 1 + |g⁻¹| * (1 + ∑ i, |a i|) := by
  have ha : 0 ≤ ∑ i, |a i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ => ?_
  rw [physicalTiltedArrayCLM_apply]
  have ht : ‖timeMask ξ‖ ≤ ‖ξ‖ := singleMask_norm ξ none
  have hs (i : Fin 2) : ‖sideMask ξ i‖ ≤ ‖ξ‖ := singleMask_norm ξ (sideIndex i)
  unfold physicalTiltedArray
  calc
    _ ≤ ‖spatialMask ξ‖ + ‖g⁻¹ • (timeMask ξ - ∑ i, a i • sideMask ξ i)‖ :=
      norm_add_le _ _
    _ ≤ ‖ξ‖ + |g⁻¹| * ((1+∑ i, |a i|) * ‖ξ‖) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (spatialMask_norm ξ)
        (mul_le_mul_of_nonneg_left (fixed_array_norm a (timeMask ξ) (sideMask ξ) ht hs) (abs_nonneg _))
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.physicalTiltedArrayCLM_norm
