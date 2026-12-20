import FriedrichsRemainderNorm
import Mathlib.Data.ENNReal.BigOperators

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal

variable {X E I : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X}

theorem lp_norm_le_positive_jet_sum
    (s : Finset I) (J : I → X → E) (hj : ∀ j ∈ s, MemLp (J j) 2 μ)
    {R : X → E} (hR : MemLp R 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ x ∂μ, ‖R x‖ ≤ C * ∑ j ∈ s, ‖J j x‖) :
    ‖hR.toLp R‖ ≤ C * ∑ j ∈ s, (eLpNorm (J j) 2 μ).toReal := by
  have hf : ∀ j ∈ s, eLpNorm (J j) 2 μ ≠ ⊤ := fun j hj' => (hj j hj').2.ne
  have hfin : ENNReal.ofReal C * ∑ j ∈ s, eLpNorm (J j) 2 μ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr hf)
  have hle := ENNReal.toReal_mono hfin (norm_le_positive_jet_sum s J hj hC h)
  rw [Lp.norm_toLp]
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ENNReal.toReal_sum hf] at hle

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.lp_norm_le_positive_jet_sum
