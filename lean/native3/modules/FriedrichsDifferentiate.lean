import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.OfBasis

namespace Cusp.LocalConstruction

open MeasureTheory
open scoped Convolution

variable {G E : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On the Euclidean cover, one derivative hits the compact kernel, not
the periodically lifted input. No global integrability of that lift is
needed. -/
theorem kernel_smul_convolution_fderiv
    (k : G → ℝ) (v : G → E)
    (hk : HasCompactSupport k) (hk' : ContDiff ℝ 1 k)
    (hv : LocallyIntegrable v μ) (x h : G) :
    fderiv ℝ (fun y : G => ∫ z, k z • v (y - z) ∂μ) x h =
      ∫ z, (fderiv ℝ k z h) • v (x - z) ∂μ := by
  have hi := (hk.fderiv ℝ).convolutionExists_left
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompL G) (hk'.continuous_fderiv le_rfl) hv x
  have hD := (hk.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hk' hv x).fderiv
  change fderiv ℝ (fun y : G => ∫ z, k z • v (y - z) ∂μ) x =
    ∫ z, (ContinuousLinearMap.lsmul ℝ ℝ).precompL G (fderiv ℝ k z) (v (x - z)) ∂μ at hD
  rw [hD, ContinuousLinearMap.integral_apply hi]
  rfl

end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.kernel_smul_convolution_fderiv
