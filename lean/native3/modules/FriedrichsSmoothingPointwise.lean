import FriedrichsAverageL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace Cusp.LocalConstruction
open MeasureTheory Set
open scoped ENNReal
variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {ν : Measure Z}

theorem smoothing_pointwise_of_cell (s : Set Z) (f : Z → X) (k : Z → ℝ) (v : X → E)
    (hf : MeasurePreserving f (ν.restrict s) μ) (hk : Measurable k)
    (hv : StronglyMeasurable v) (hs : ∀ z ∉ s, k z = 0) :
    ‖∫ z, k z • v (f z) ∂ν‖ₑ ≤ eLpNorm k 2 (ν.restrict s) * eLpNorm v 2 μ := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => show k z • v (f z) = 0 by rw [hs z hz, zero_smul])]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  simp_rw [enorm_smul]
  have h₂ : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (ν.restrict s) h₂
    hk.enorm.aemeasurable (hv.comp_measurable hf.measurable).aestronglyMeasurable.enorm
  have hnorm (h : Z → E) :
      eLpNorm h 2 (ν.restrict s) = (∫⁻ z in s, ‖h z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num
  have hnormk : eLpNorm k 2 (ν.restrict s) =
      (∫⁻ z in s, ‖k z‖ₑ ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num
  rw [← hnormk, ← hnorm (v ∘ f),
    eLpNorm_comp_measurePreserving hv.aestronglyMeasurable hf] at hh
  exact hh
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.smoothing_pointwise_of_cell
