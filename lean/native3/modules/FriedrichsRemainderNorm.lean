import FriedrichsRemainderLp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal

variable {X E I : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X}

/-- The finite pointwise positive-jet envelope becomes a true L² bound,
not just a statement of membership. -/
theorem norm_le_positive_jet_sum (s : Finset I) (J : I → X → E)
    (hj : ∀ j ∈ s, MemLp (J j) 2 μ) {R : X → E} {C : ℝ} (hC : 0 ≤ C)
    (hR : ∀ᵐ x ∂μ, ‖R x‖ ≤ C * ∑ j ∈ s, ‖J j x‖) :
    eLpNorm R 2 μ ≤ ENNReal.ofReal C * ∑ j ∈ s, eLpNorm (J j) 2 μ := by
  let δ : X → ℝ := ∑ j ∈ s, fun x => ‖J j x‖
  have hmono : eLpNorm R 2 μ ≤ eLpNorm (C • δ) 2 μ := by
    apply eLpNorm_mono_ae_real
    filter_upwards [hR] with x hx
    simpa only [δ, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] using hx
  have htri : eLpNorm δ 2 μ ≤ ∑ j ∈ s, eLpNorm (J j) 2 μ := by
    have h := eLpNorm_sum_le (μ := μ) (p := 2) (s := s)
      (f := fun j x => ‖J j x‖)
      (fun j hj' => (hj j hj').aestronglyMeasurable.norm) (by norm_num)
    simpa only [δ, eLpNorm_norm] using h
  calc
    _ ≤ _ := hmono
    _ ≤ ‖C‖ₑ * eLpNorm δ 2 μ := eLpNorm_const_smul_le
    _ ≤ _ := by
      rw [← ofReal_norm, Real.norm_of_nonneg hC]
      exact mul_le_mul_left' htri _

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.norm_le_positive_jet_sum
