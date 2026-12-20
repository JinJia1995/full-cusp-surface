import FriedrichsRepoSourceFirstNorm
import FriedrichsPointwiseJetConsistency

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Reg
open scoped ContDiff NNReal
noncomputable section
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def pointTransport (A : Fin 3 → E → E →L[ℝ] E)
    (V : Cylinder3 p q → E) (x : Cylinder3 p q) : E :=
  ∑ j, A j (V x) (cylinderJet ax [j] V x)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pointTransport_first_bound
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ ∞ (V ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (K L : Fin 3 → ℝ≥0) (hK : ∀ j y, ‖A j y‖ ≤ K j) (hL : ∀ j, LipschitzWith (L j) (A j))
    (M : ℝ≥0) (hM : ∀ α, α.length ≤ 2 → ∀ x, ‖cylinderJet ax α V x‖ ≤ M)
    (k : Fin 3) (x : Cylinder3 p q) :
    ‖cylinderJet ax [k] (pointTransport A V) x‖ ≤ ∑ j : Fin 3,
      ((K j : ℝ)*M + (L j : ℝ)*M*M) := by
  let G := fun j y => A j (V y) (cylinderJet ax [j] V y)
  have hG (j : Fin 3) : ContDiff ℝ ∞ (G j ∘ cover3) :=
    ((hA j).comp hV).clm_apply (cylinderJet_comp_cover_smooth ax [j] V hV)
  have he : cylinderJet ax [k] (pointTransport A V) x =
      ∑ j : Fin 3, cylinderJet ax [k] (G j) x := by
    unfold cylinderJet
    have hsum : (pointTransport A V ∘ cover3) = ∑ j : Fin 3, G j ∘ cover3 := by
      funext z
      simp only [Finset.sum_apply, Function.comp_apply,pointTransport,G]
    rw [hsum]
    exact (mixed_sum_local ax [k] Finset.univ (fun j => (hG j).contDiffAt)).2
  rw [he]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  change ‖cylinderJet ax [k] (fun y => A j (V y) (cylinderJet ax [j] V y)) x‖ ≤ _
  rw [cylinderTransport_firstJet_formula V hV (A j) (hA j) j k x]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact ((A j (V x)).le_opNorm _).trans
      (mul_le_mul (hK j _) (hM [j,k] (by simp) x) (norm_nonneg _) (K j).2)
  · exact ((fderiv ℝ (A j) (V x) (cylinderJet ax [k] V x)).le_opNorm _).trans
      (mul_le_mul (((fderiv ℝ (A j) (V x)).le_opNorm _).trans
            (mul_le_mul (norm_fderiv_le_of_lipschitz ℝ (hL j)) (hM [k] (by simp) x) (norm_nonneg _) (L j).2))
        (hM [j] (by simp) x) (norm_nonneg _) (mul_nonneg (L j).2 M.2))

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem pointTransport_smooth
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ ∞ (V ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j)) :
    ContDiff ℝ ∞ (pointTransport A V ∘ cover3) := by
  change ContDiff ℝ ∞ (fun z => ∑ j : Fin 3, A j (V (cover3 z)) (cylinderJet ax [j] V (cover3 z)))
  apply ContDiff.sum
  intro j _
  exact ((hA j).comp hV).clm_apply (cylinderJet_comp_cover_smooth ax [j] V hV)

omit [Fact (0 < p)] [Fact (0 < q)] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem transport_evaluation_difference
    (A : Fin 3 → E → E →L[ℝ] E) (L K : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (u v : E) (P Q : Fin 3 → E) (M δ : ℝ)
    (hP : ∀ j, ‖P j‖ ≤ M) (hδ : ‖u-v‖ ≤ δ) (hD : ∀ j, ‖P j-Q j‖ ≤ δ) :
    ‖(∑ j, A j u (P j)) - ∑ j, A j v (Q j)‖ ≤ (∑ j : Fin 3, ((L j : ℝ)*M+(K j : ℝ)))*δ := by
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
  have he : A j u (P j) - A j v (Q j) =
      (A j u-A j v) (P j) + A j v (P j-Q j) := by simp only [ContinuousLinearMap.sub_apply,map_sub]; abel
  rw [he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hh := (hA j).dist_le_mul u v
    rw [dist_eq_norm,dist_eq_norm] at hh
    calc
      _ ≤ ‖A j u-A j v‖*‖P j‖ := (A j u-A j v).le_opNorm _
      _ ≤ ((L j : ℝ)*δ)*M := mul_le_mul
        (hh.trans (mul_le_mul_of_nonneg_left hδ (L j).2)) (hP j) (norm_nonneg _) (mul_nonneg (L j).2 ((norm_nonneg _).trans hδ))
      _ = _ := by ring
  · exact ((A j v).le_opNorm _).trans
      (mul_le_mul (hK j v) (hD j) (norm_nonneg _) (K j).2)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.pointTransport_first_bound
#print axioms Cusp.LocalConstruction.transport_evaluation_difference
