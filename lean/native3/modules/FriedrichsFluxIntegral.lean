import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace Cusp.LocalConstruction

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]

/-- The integral of a derivative along measure-preserving translations vanishes.
We integrate first along a unit time segment; no differentiation under the
spatial integral is required. -/
theorem integral_directional_eq_zero (T : ℝ → X ≃ᵐ X)
    (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hTm : Measurable (fun p : X × ℝ => T p.2 p.1))
    (f g : X → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hgM : Measurable g)
    (hc : ∀ x, Continuous (fun t => g (T t x)))
    (hd : ∀ x t, HasDerivAt (fun s => f (T s x)) (g (T t x)) t) :
    (∫ x, g x ∂μ) = 0 := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  let G := fun p : X × ℝ => g (T p.2 p.1)
  have hm : AEStronglyMeasurable G (μ.prod ν) := (hgM.comp hTm).stronglyMeasurable.aestronglyMeasurable
  have hsec (t : ℝ) : Integrable (fun x => g (T t x)) μ :=
    ((hT t).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hGn : Integrable G (μ.prod ν) := by
    apply (integrable_prod_iff' hm).mpr
    refine ⟨Filter.Eventually.of_forall hsec, ?_⟩
    have he (t : ℝ) : (∫ x, ‖G (x,t)‖ ∂μ) = ∫ x, ‖g x‖ ∂μ :=
      (hT t).integral_comp' (fun x => ‖g x‖)
    simp_rw [he]
    exact integrable_const _
  have ftc (x : X) : (∫ t, G (x,t) ∂ν) = f (T 1 x) - f (T 0 x) := by
    have hi : IntervalIntegrable (fun t => g (T t x)) volume 0 1 :=
      (hc x).intervalIntegrable _ _
    have eqn := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd x t) hi
    rwa [intervalIntegral.integral_of_le zero_le_one] at eqn
  have hfT (t : ℝ) : Integrable (fun x => f (T t x)) μ :=
    ((hT t).integrable_comp hf.aestronglyMeasurable).mpr hf
  calc
    _ = ∫ t, ∫ x, G (x,t) ∂μ ∂ν := by
      have he (t : ℝ) : (∫ x, G (x,t) ∂μ) = ∫ x, g x ∂μ := (hT t).integral_comp' g
      simp_rw [he]
      simp [ν]
    _ = ∫ x, ∫ t, G (x,t) ∂ν ∂μ := (integral_integral_swap hGn).symm
    _ = ∫ x, (f (T 1 x) - f (T 0 x)) ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall ftc)
    _ = 0 := by
      rw [integral_sub (hfT 1) (hfT 0), (hT 1).integral_comp' f, (hT 0).integral_comp' f, sub_self]

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.integral_directional_eq_zero
