import FriedrichsAverageL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Cusp.LocalConstruction
open MeasureTheory Set
open scoped ENNReal
noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- One directional translation costs one L² directional derivative,
without any support or trace condition in the base variable. -/
theorem directional_translation_eLpNorm (T : ℝ → X → X)
    (hs : ∀ t, MeasurePreserving (T t) μ μ)
    (hj : Measurable (fun p : X × ℝ => T p.2 p.1))
    (u w : X → E) (hw : Measurable (fun x => ‖w x‖ₑ))
    (hc : ∀ x, Continuous (fun t => w (T t x)))
    (a : ℝ)
    (hd : ∀ x t, HasDerivAt (fun s => u (T s x)) (a • w (T t x)) t) :
    eLpNorm (fun x => u (T 1 x) - u (T 0 x)) 2 μ ≤ ‖a‖ₑ * eLpNorm w 2 μ := by
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 1)
  haveI : IsProbabilityMeasure ν := ⟨by simp [ν, Real.volume_Ioc]⟩
  let F := fun x t => a • w (T t x)
  have heq (x : X) : (∫ t, F x t ∂ν) = u (T 1 x) - u (T 0 x) := by
    have hI : IntervalIntegrable (F x) volume 0 1 := ((hc x).const_smul a).intervalIntegrable _ _
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd x t) hI
    rwa [intervalIntegral.integral_of_le zero_le_one] at h
  have h := average_eLpNorm_le (μ := μ) (ν := ν) T w F ‖a‖ₑ hs
    (hw.comp hj) hw (fun x t => le_of_eq (enorm_smul a (w (T t x))))
  simpa only [heq] using h

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.directional_translation_eLpNorm
