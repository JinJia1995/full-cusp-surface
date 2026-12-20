import FriedrichsActualCommutator
import FriedrichsActualAdjoint
import Mathlib.MeasureTheory.Function.L2Space

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped InnerProductSpace NNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem repoKernelCLM_fluxError
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (B A : Cylinder3 p q → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B volume) (hA : AEStronglyMeasurable A volume)
    {K M : ℝ} (hK : ∀ᵐ x ∂volume, ‖B x‖ ≤ K) (hM : ∀ᵐ x ∂volume, ‖A x‖ ≤ M)
    (hM₀ : 0 ≤ M) {L : ℝ≥0} (hlip : LipschitzWith L (B ∘ cover3))
    (v : Point 2) (u : L2Cylinder p q E) :
    |⟪repoKernelCLM hr i hp hq (coefficientLp B hB hK u) -
        coefficientLp B hB hK (repoKernelCLM hr i hp hq u),
      coefficientLp A hA hM (repoDerivativeCLM hr i hp hq v u)⟫_ℝ| ≤
      ((L : ℝ) * M * (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z v‖)) * ‖u‖ ^ 2 := by
  let a := (Cusp.Cartesian.smoothingBump 2 hr i).rOut
  let c := ∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z v‖
  have ha : 0 < a := (Cusp.Cartesian.smoothingBump 2 hr i).rOut_pos
  have h₁ := repoKernelCLM_commutator hr i hp hq B hB hK hlip u
  have h₂ := (coefficientLp_norm A hA hM (repoDerivativeCLM hr i hp hq v u)).trans
      (mul_le_mul_of_nonneg_left (repoDerivativeCLM_scaled_bound hr i hp hq v u) hM₀)
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul h₁ h₂ (norm_nonneg _) (mul_nonneg (mul_nonneg L.2 ha.le) (norm_nonneg _))).trans_eq
  change ((L : ℝ) * a * ‖u‖) * (M * ((c/a) * ‖u‖)) = ((L : ℝ) * M * c) * ‖u‖ ^ 2
  field_simp [ha.ne']
  ring


theorem repoKernelCLM_principal_split_error
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (B A : Cylinder3 p q → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B volume) (hA : AEStronglyMeasurable A volume)
    {K M : ℝ} (hK : ∀ᵐ x ∂volume, ‖B x‖ ≤ K) (hM : ∀ᵐ x ∂volume, ‖A x‖ ≤ M)
    (hM₀ : 0 ≤ M) {L : ℝ≥0} (hlip : LipschitzWith L (B ∘ cover3))
    (v : Point 2) (u : L2Cylinder p q E) :
    |⟪coefficientLp B hB hK u,
        repoKernelCLM hr i hp hq (coefficientLp A hA hM (repoDerivativeCLM hr i hp hq v u))⟫_ℝ -
      ⟪coefficientLp B hB hK (repoKernelCLM hr i hp hq u),
        coefficientLp A hA hM (repoDerivativeCLM hr i hp hq v u)⟫_ℝ| ≤
      ((L : ℝ) * M * (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z v‖)) * ‖u‖ ^ 2 := by
  rw [repoKernelCLM_adjoint hr i hp hq, ← inner_sub_left]
  exact repoKernelCLM_fluxError hr i hp hq B A hB hA hK hM hM₀ hlip v u

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernelCLM_fluxError
#print axioms Cusp.LocalConstruction.repoKernelCLM_principal_split_error
