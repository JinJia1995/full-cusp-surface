import FriedrichsActualPrincipalBound
import Mathlib.Analysis.Calculus.MeanValue

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff InnerProductSpace NNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem lipschitzWith_axes3_of_derivative
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (V : Point 2 → F) (hV : Differentiable ℝ V) {M : ℝ≥0}
    (hM : ∀ x j, ‖fderiv ℝ V x (ax j)‖ ≤ M) :
    LipschitzWith (3*M) V := by
  apply lipschitzWith_of_nnnorm_fderiv_le hV
  intro x
  change ‖fderiv ℝ V x‖ ≤ ((3*M : ℝ≥0) : ℝ)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have he : (∑ j : Fin 3, y j • ax j) = y := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp [mul_ite]
  calc
    ‖fderiv ℝ V x y‖ = ‖∑ j : Fin 3, y j • (fderiv ℝ V x (ax j))‖ := by
      simp only [← map_smul, ← map_sum, he]
    _ ≤ ∑ j : Fin 3, ‖y j • fderiv ℝ V x (ax j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, ‖y‖ * (M : ℝ) := Finset.sum_le_sum fun j _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm y j) (hM x j) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]; ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem coefficient_product_lipschitz (B A : E → E →L[ℝ] E) {K M L N : ℝ≥0}
    (hK : ∀ y, ‖B y‖ ≤ K) (hM : ∀ y, ‖A y‖ ≤ M)
    (hL : LipschitzWith L B) (hN : LipschitzWith N A) :
    LipschitzWith (L*M+K*N) (fun y => (B y).comp (A y)) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  have he : (B x).comp (A x) - (B y).comp (A y) =
      (B x-B y).comp (A x) + (B y).comp (A x-A y) := by
    ext z
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  rw [he]
  calc
    _ ≤ ‖(B x-B y).comp (A x)‖ + ‖(B y).comp (A x-A y)‖ := norm_add_le _ _
    _ ≤ ((L : ℝ)*‖x-y‖)*(M : ℝ) + (K : ℝ)*((N : ℝ)*‖x-y‖) := add_le_add
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        ((lipschitzWith_iff_norm_sub_le.mp hL) x y) (hM x) (norm_nonneg _) (by positivity)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
        (hK y) ((lipschitzWith_iff_norm_sub_le.mp hN) x y) (norm_nonneg _) K.2))
    _ = _ := by push_cast; ring

/-- Once the low slice jets are bounded, the actual coefficient of the
principal energy estimate is independent of the mollifier radius. -/
theorem repo_principal_pair_of_state_gradient [SecondCountableTopology (E →L[ℝ] E)]
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ 1 (V ∘ cover3))
    (B A : E → E →L[ℝ] E) (hBs : ContDiff ℝ 1 B) (hAs : ContDiff ℝ 1 A)
    (hBm : AEStronglyMeasurable (B ∘ V) volume) (hAm : AEStronglyMeasurable (A ∘ V) volume)
    {K M L N Mv : ℝ≥0} (hK : ∀ y, ‖B y‖ ≤ K) (hM : ∀ y, ‖A y‖ ≤ M)
    (hL : LipschitzWith L B) (hN : LipschitzWith N A)
    (hMv : ∀ z j, ‖fderiv ℝ (V ∘ cover3) z (ax j)‖ ≤ Mv)
    (hBS : ∀ x v w, ⟪B (V x) v,w⟫_ℝ = ⟪v,B (V x) w⟫_ℝ)
    (hSym : ∀ x v w, ⟪(B (V x)).comp (A (V x)) v,w⟫_ℝ =
      ⟪v,(B (V x)).comp (A (V x)) w⟫_ℝ)
    (j : Fin 3) (u : L2Cylinder p q E) :
    |⟪coefficientLp (B ∘ V) hBm (Filter.Eventually.of_forall fun x => hK (V x)) u,
      repoKernelCLM hr i hp hq (coefficientLp (A ∘ V) hAm
        (Filter.Eventually.of_forall fun x => hM (V x))
        (repoDerivativeCLM hr i hp hq (ax j) u))⟫_ℝ| ≤
      (((((L*M+K*N)*(3*Mv) : ℝ≥0) : ℝ))/2 +
        ((L*(3*Mv) : ℝ≥0) : ℝ)*(M : ℝ)*
          (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z (ax j)‖)) * ‖u‖^2 := by
  let C := fun x => (B (V x)).comp (A (V x))
  let C' := cylinderJet ax [j] C
  let comp : (E →L[ℝ] E) →L[ℝ] ((E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) :=
    ContinuousLinearMap.compL ℝ E E E
  have hcomp : ContDiff ℝ 1 (⇑comp) := by
    exact ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E →L[ℝ] E)
      (F := (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E)) (n := 1) comp
  have hCV : ContDiff ℝ 1 (C ∘ cover3) :=
    (hcomp.comp (hBs.comp hV)).clm_apply (hAs.comp hV)
  have hl := lipschitzWith_axes3_of_derivative _ (hV.differentiable (by simp)) hMv
  have hlC : LipschitzWith ((L*M+K*N)*(3*Mv)) (C ∘ cover3) :=
    (coefficient_product_lipschitz B A hK hM hL hN).comp hl
  have hC'x (z : Point 2) : C' (cover3 z) = fderiv ℝ (C ∘ cover3) z (ax j) :=
    cylinderJet_cover3 ax [j] C z
  have hC' : Continuous (C' ∘ cover3) := by
    change Continuous (fun z => C' (cover3 z))
    simp_rw [hC'x]
    exact (hCV.continuous_fderiv (by simp)).clm_apply continuous_const
  have hCd (z : Point 2) : HasDerivAt (fun s : ℝ => C (cover3 (z+s • ax j))) (C' (cover3 z)) 0 := by
    have ht : HasDerivAt (fun s : ℝ => z+s • ax j) (ax j) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (ax j)).const_add z)
    have hh := ((hCV.differentiable (by simp)) (z+(0 : ℝ) • ax j)).hasFDerivAt.comp_hasDerivAt 0 ht
    simpa only [hC'x, zero_smul, add_zero] using hh
  have hv : ‖ax j‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro a
    by_cases ha : a = j <;> simp [Pi.single_apply, ha]
  have hD (x : Cylinder3 p q) : ‖C' x‖ ≤ (((L*M+K*N)*(3*Mv) : ℝ≥0) : ℝ) := by
    obtain ⟨z,rfl⟩ : ∃ z, cover3 z = x := ⟨cylinderSection x, cover3_cylinderSection x⟩
    rw [hC'x]
    exact ((fderiv ℝ (C ∘ cover3) z).le_opNorm _).trans
      ((mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hlC) hv (norm_nonneg _) (by positivity)).trans_eq (mul_one _))
  exact repo_principal_pair_of_contDiff_cover hr i hp hq (B ∘ V) (A ∘ V) C C' hBm hAm
    (Filter.Eventually.of_forall fun x => hK (V x)) (Filter.Eventually.of_forall fun x => hM (V x))
    K.2 M.2 (hL.comp hl) hBS j u (fun _ => rfl) hCV.continuous hC' hCd hSym
    (Filter.Eventually.of_forall hD) (by positivity)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_principal_pair_of_state_gradient
