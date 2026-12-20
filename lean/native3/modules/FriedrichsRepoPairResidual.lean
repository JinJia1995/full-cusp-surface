import FriedrichsRepoScaledDifference
import FriedrichsCoefficientOperator

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ContDiff NNReal
noncomputable section
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option maxHeartbeats 700000

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Compare two exact frozen equations, retaining the first coefficient
on the left. The error charges an L² state mismatch and the two
consistency defects, but not a derivative of the mismatch. -/
theorem frozen_pair_residual
    (V W : Cylinder3 p q → E) (d : L2Cylinder p q E)
    (hd : (⇑d : Cylinder3 p q → E) =ᵐ[volume] fun x => W x - V x)
    (A : Fin 3 → E → E →L[ℝ] E)
    (K L : Fin 3 → ℝ≥0) (hA : ∀ j, LipschitzWith (L j) (A j))
    (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (hV : ∀ j, AEStronglyMeasurable (A j ∘ V) volume)
    (hW : ∀ j, AEStronglyMeasurable (A j ∘ W) volume)
    (g g₂ b : Fin 3 → L2Cylinder p q E)
    (M : ℝ) (hM : ∀ j, ∀ᵐ x ∂volume, ‖(g₂ j + b j) x‖ ≤ M)
    (u₁' u₂' : L2Cylinder p q E) {e₁ e₂ : ℝ}
    (he₁ : ‖u₁' + ∑ j, coefficientLp (A j ∘ V) (hV j)
      (Filter.Eventually.of_forall fun x => hK j (V x)) (g j + b j)‖ ≤ e₁)
    (he₂ : ‖u₂' + ∑ j, coefficientLp (A j ∘ W) (hW j)
      (Filter.Eventually.of_forall fun x => hK j (W x)) (g₂ j + b j)‖ ≤ e₂) :
    ∃ R : L2Cylinder p q E,
      u₁' - u₂' = -(∑ j, coefficientLp (A j ∘ V) (hV j)
        (Filter.Eventually.of_forall fun x => hK j (V x)) (g j-g₂ j)) + R ∧
      ‖R‖ ≤ e₁+e₂+(∑ j : Fin 3, (L j : ℝ)*M) * ‖d‖ := by
  classical
  let C := fun j => coefficientCLM (A j ∘ V) (hV j) (Filter.Eventually.of_forall fun x => hK j (V x))
  let D := fun j => coefficientCLM (A j ∘ W) (hW j) (Filter.Eventually.of_forall fun x => hK j (W x))
  let F₁ := u₁' + ∑ j, C j (g j+b j)
  let F₂ := u₂' + ∑ j, D j (g₂ j+b j)
  have hdiff (j : Fin 3) : ‖(D j-C j) (g₂ j+b j)‖ ≤ ((L j : ℝ)*M)*‖d‖ := by
    let hA' : AEStronglyMeasurable (fun x => A j (W x)-A j (V x)) volume :=
      (hW j).sub (hV j)
    let hB' : ∀ᵐ x ∂volume, ‖A j (W x)-A j (V x)‖ ≤ (K j : ℝ)+(K j : ℝ) :=
      Filter.Eventually.of_forall fun x => (norm_sub_le _ _).trans (add_le_add (hK j _) (hK j _))
    have he : (D j-C j) (g₂ j+b j) =
        coefficientLp (fun x => A j (W x)-A j (V x)) hA' hB' (g₂ j+b j) := by
      rw [ContinuousLinearMap.sub_apply]
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (D j (g₂ j+b j)) (C j (g₂ j+b j)),
        coefficientLp_ae _ (hW j) (Filter.Eventually.of_forall fun x => hK j (W x)) (g₂ j+b j),
        coefficientLp_ae _ (hV j) (Filter.Eventually.of_forall fun x => hK j (V x)) (g₂ j+b j),
        coefficientLp_ae _ hA' hB' (g₂ j+b j)] with x hx hdx hcx hy
      rw [hx,Pi.sub_apply,hy]
      exact congrArg₂ (· - ·) hdx hcx
    rw [he]
    exact coefficientLp_diff_state_bound (A j) (hA j) W V d (g₂ j+b j) hd (hM j) hA' hB'
  refine ⟨F₁ - F₂ + ∑ j, (D j-C j) (g₂ j+b j), ?_, ?_⟩
  · have h := frozen_transport_difference C D (fun j => g j+b j) (fun j => g₂ j+b j)
      u₁' u₂' F₁ F₂ rfl rfl
    simpa only [add_sub_add_right_eq_sub] using h
  · have hsum : ‖∑ j, (D j-C j) (g₂ j+b j)‖ ≤ (∑ j : Fin 3, (L j : ℝ)*M) * ‖d‖ := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hdiff j)
    exact (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add he₁ he₂)) hsum)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.frozen_pair_residual
