import FriedrichsCylinderFluxIntegral
import FriedrichsActualFluxError

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped InnerProductSpace NNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem repoKernelCLM_principal_bound
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (B A C' : Cylinder3 p q → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B volume) (hA : AEStronglyMeasurable A volume)
    {K M : ℝ} (hK : ∀ᵐ x ∂volume, ‖B x‖ ≤ K) (hM : ∀ᵐ x ∂volume, ‖A x‖ ≤ M)
    (hM₀ : 0 ≤ M) {L : ℝ≥0} (hlip : LipschitzWith L (B ∘ cover3))
    (hBS : ∀ x u w, ⟪B x u, w⟫_ℝ = ⟪u, B x w⟫_ℝ)
    (v : Point 2) (u : L2Cylinder p q E)
    (W W' : Cylinder3 p q → E)
    (hWae : ⇑(repoKernelCLM hr i hp hq u) =ᵐ[volume] W)
    (hW'ae : ⇑(repoDerivativeCLM hr i hp hq v u) =ᵐ[volume] W')
    (hW : ∀ z : Point 2, HasDerivAt (fun s : ℝ => W (cover3 (z+s • v))) (W' (cover3 z)) 0)
    (C : Cylinder3 p q → E →L[ℝ] E) (hCeq : ∀ x, C x = (B x).comp (A x))
    (hC : ∀ z : Point 2, HasDerivAt (fun s : ℝ => C (cover3 (z+s • v))) (C' (cover3 z)) 0)
    (hSym : ∀ x a b, ⟪C x a, b⟫_ℝ = ⟪a, C x b⟫_ℝ)
    (hf : Integrable (fun x => ⟪W x, C x (W x)⟫_ℝ))
    (h₂ : Integrable (fun x => ⟪W x, C' x (W x)⟫_ℝ))
    (hgM : Measurable (fun x => 2 * ⟪W x, C x (W' x)⟫_ℝ + ⟪W x, C' x (W x)⟫_ℝ))
    (hc : ∀ z : Point 2, Continuous (fun t : ℝ =>
      2 * ⟪W (cover3 (z+t • v)), C (cover3 (z+t • v)) (W' (cover3 (z+t • v)))⟫_ℝ +
        ⟪W (cover3 (z+t • v)), C' (cover3 (z+t • v)) (W (cover3 (z+t • v)))⟫_ℝ))
    {D : ℝ} (hD : ∀ᵐ x ∂volume, ‖C' x‖ ≤ D) (hD₀ : 0 ≤ D) :
    |⟪coefficientLp B hB hK u,
        repoKernelCLM hr i hp hq (coefficientLp A hA hM (repoDerivativeCLM hr i hp hq v u))⟫_ℝ| ≤
      (D / 2 + (L : ℝ) * M * (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z v‖)) * ‖u‖ ^ 2 := by
  let J := (repoKernelCLM hr i hp hq : L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
  let dU := repoDerivativeCLM hr i hp hq v u
  let fA := coefficientLp A hA hM dU
  let fB := coefficientLp B hB hK (J u)
  have hprod : (fun x => ⟪fB x, fA x⟫_ℝ) =ᵐ[volume] fun x => ⟪W x, C x (W' x)⟫_ℝ := by
    filter_upwards [coefficientLp_ae A hA hM dU, coefficientLp_ae B hB hK (J u), hWae, hW'ae]
      with x ha hb hw hw'
    rw [show fA x = A x (dU x) from ha, show fB x = B x ((J u) x) from hb]
    rw [show (J u) x = W x from hw, show dU x = W' x from hw', hBS, hCeq]
    rfl
  have h₁ : Integrable (fun x => ⟪W x, C x (W' x)⟫_ℝ) :=
    (MeasureTheory.L2.integrable_inner fB fA).congr hprod
  have hwSq := (Lp.memLp (J u)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have heSq : (fun x => ‖(J u) x‖ ^ 2) =ᵐ[volume] (fun x => ‖W x‖ ^ 2) :=
    hWae.fun_comp (fun w => ‖w‖ ^ 2)
  have hI : (∫ x, ‖W x‖ ^ 2) = ‖J u‖ ^ 2 := by
    rw [← integral_congr_ae heSq, ← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (real_inner_self_eq_norm_sq ((J u) x)).symm)
  have hmain := cylinder_principal_pair_integral_bound v W W' C C' hW hC hSym hf h₁ h₂ hgM hc
    hD (hwSq.congr heSq)
  have hmain' : |⟪fB, fA⟫_ℝ| ≤ D/2 * ‖u‖ ^ 2 := by
    rw [MeasureTheory.L2.inner_def, integral_congr_ae hprod]
    rw [hI] at hmain
    exact hmain.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (repoKernelCLM_contraction hr i hp hq u) 2) (by positivity))
  have herr := repoKernelCLM_principal_split_error hr i hp hq B A hB hA hK hM hM₀ hlip v u
  calc
    _ ≤ |⟪coefficientLp B hB hK u, J fA⟫_ℝ - ⟪fB, fA⟫_ℝ| + |⟪fB, fA⟫_ℝ| :=
      by
        conv_lhs => rw [← sub_add_cancel (⟪coefficientLp B hB hK u, J fA⟫_ℝ) (⟪fB, fA⟫_ℝ)]
        exact abs_add_le _ _
    _ ≤ _ := (add_le_add herr hmain').trans_eq (by ring)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernelCLM_principal_bound
