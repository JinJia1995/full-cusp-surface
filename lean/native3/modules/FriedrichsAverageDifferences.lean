import FriedrichsAverageL2

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {ν : Measure Z}
  [SFinite μ] [IsProbabilityMeasure ν]

/-- Uniform L² control of the individual differences controls the
L² norm of their probability average with the same constant. -/
theorem probability_average_eLpNorm_le (F : X → Z → E) (c : ℝ≥0∞)
    (hm : Measurable (fun p : X × Z => ‖F p.1 p.2‖ₑ))
    (hF : ∀ᵐ z ∂ν, eLpNorm (fun x => F x z) 2 μ ≤ c) :
    eLpNorm (fun x => ∫ z, F x z ∂ν) 2 μ ≤ c := by
  have repr (g : X → E) : eLpNorm g 2 μ ^ (2 : ℝ) =
      ∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂μ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := 2) (by norm_num))
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [repr, ENNReal.rpow_two]
  have hpoint (x : X) : ‖∫ z, F x z ∂ν‖ₑ ^ (2 : ℕ) ≤
      ∫⁻ z, ‖F x z‖ₑ ^ (2 : ℕ) ∂ν :=
    (pow_le_pow_left' (enorm_integral_le_lintegral_enorm (F x)) 2).trans
      (lintegral_sq_average_le _ (hm.comp (measurable_const.prodMk measurable_id)))
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_lintegral_swap (hm.pow_const (2 : ℕ)).aemeasurable]
  have hpow : ∀ᵐ z ∂ν, (∫⁻ x, ‖F x z‖ₑ ^ (2 : ℕ) ∂μ) ≤ c ^ (2 : ℕ) := by
    filter_upwards [hF] with z hz
    rw [← repr (fun x => F x z), ENNReal.rpow_two]
    exact pow_le_pow_left' hz 2
  simpa only [lintegral_const, measure_univ, mul_one] using (lintegral_mono_ae hpow :
    (∫⁻ z, ∫⁻ x, ‖F x z‖ₑ ^ (2 : ℕ) ∂μ ∂ν) ≤ ∫⁻ _z, c ^ (2 : ℕ) ∂ν)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.probability_average_eLpNorm_le
