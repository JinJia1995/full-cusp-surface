import FriedrichsCoefficientSpatial
import FriedrichsPhysicalPrincipal

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped ContDiff InnerProductSpace NNReal
noncomputable section
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem physical_pair_of_state_gradient [SecondCountableTopology (E →L[ℝ] E)]
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ 1 (V ∘ cover3))
    (B A : E → E →L[ℝ] E) (hBs : ContDiff ℝ 1 B) (hAs : ContDiff ℝ 1 A)
    (hBm : AEStronglyMeasurable (B ∘ V) volume) (hAm : AEStronglyMeasurable (A ∘ V) volume)
    {K M L N Mv : ℝ≥0} (hK : ∀ y, ‖B y‖ ≤ K) (hM : ∀ y, ‖A y‖ ≤ M)
    (hL : LipschitzWith L B) (hN : LipschitzWith N A)
    (hMv : ∀ z j, ‖fderiv ℝ (V ∘ cover3) z (ax j)‖ ≤ Mv)
    (hBS : ∀ x v w, ⟪B (V x) v,w⟫_ℝ = ⟪v,B (V x) w⟫_ℝ)
    (hSym : ∀ x v w, ⟪(B (V x)).comp (A (V x)) v,w⟫_ℝ =
      ⟪v,(B (V x)).comp (A (V x)) w⟫_ℝ)
    (j : Fin 3) (W : Cylinder3 p q → E) (J J' : L2Cylinder p q E)
    (hWs : ContDiff ℝ ∞ (W ∘ cover3))
    (hWae : (⇑J : Cylinder3 p q → E) =ᵐ[volume] W)
    (hWa' : (⇑J' : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] W) :
    |⟪coefficientLp (B ∘ V) hBm (Filter.Eventually.of_forall fun x => hK (V x)) J,
      coefficientLp (A ∘ V) hAm (Filter.Eventually.of_forall fun x => hM (V x)) J'⟫_ℝ| ≤
      ((((L*M+K*N)*(3*Mv) : ℝ≥0) : ℝ)/2) * ‖J‖^2 := by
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
  exact physical_principal_pair (B ∘ V) (A ∘ V) C C' hBm hAm
    (Filter.Eventually.of_forall fun x => hK (V x)) (Filter.Eventually.of_forall fun x => hM (V x))
    K.2 hBS j W J J' hWs hWae hWa' (fun _ => rfl) hCV.continuous hC' hCd hSym
    (Filter.Eventually.of_forall hD)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.physical_pair_of_state_gradient
