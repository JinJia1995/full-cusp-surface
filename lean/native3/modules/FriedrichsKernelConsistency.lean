import FriedrichsAverageDifferences
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal
noncomputable section

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {μ : Measure X} {ν : Measure Z} [SFinite μ]

theorem kernel_difference_eLpNorm (S : Z → X → X) (u : X → E)
    (k : Z → ℝ) (hkn : ∀ z, 0 ≤ k z) (hkm : Measurable k) (hki : Integrable k ν)
    (hk1 : (∫ z, k z ∂ν) = 1) (c : ℝ≥0∞)
    (hm : Measurable (fun p : X × Z => ‖u (S p.2 p.1) - u p.1‖ₑ))
    (hint : ∀ x, Integrable (fun z => k z • u (S z x)) ν)
    (hb : ∀ z, k z ≠ 0 → eLpNorm (fun x => u (S z x) - u x) 2 μ ≤ c) :
    eLpNorm (fun x => (∫ z, k z • u (S z x) ∂ν) - u x) 2 μ ≤ c := by
  let d := fun z => Real.toNNReal (k z)
  have hdm : Measurable d := hkm.real_toNNReal
  have hd (z : Z) : (d z : ℝ) = k z := Real.coe_toNNReal _ (hkn z)
  let ν' := ν.withDensity (fun z => (d z : ℝ≥0∞))
  haveI : IsProbabilityMeasure ν' := ⟨by
    change ν.withDensity _ Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    change (∫⁻ z, ENNReal.ofReal (k z) ∂ν) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal hki (Filter.Eventually.of_forall hkn), hk1]
    norm_num⟩
  let F := fun x z => u (S z x) - u x
  have hb' : ∀ᵐ z ∂ν', eLpNorm (fun x => F x z) 2 μ ≤ c := by
    apply (ae_withDensity_iff hdm.coe_nnreal_ennreal).mpr
    exact Filter.Eventually.of_forall fun z hn => hb z (by
      intro hz
      apply hn
      simp [d, hz])
  have h := probability_average_eLpNorm_le (μ := μ) (ν := ν') F c hm hb'
  have H (x : X) : (∫ z, F x z ∂ν') = (∫ z, k z • u (S z x) ∂ν) - u x := by
    rw [integral_withDensity_eq_integral_smul hdm]
    change (∫ z, (d z : ℝ) • F x z ∂ν) = _
    simp only [hd, F, smul_sub]
    rw [integral_sub (hint x) (hki.smul_const _), integral_smul_const, hk1, one_smul]
  simpa only [H] using h

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.kernel_difference_eLpNorm
