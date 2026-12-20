import FriedrichsRepoBarrierInputs

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENNReal NNReal
noncomputable section
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Bounds the exact sum of lower-order source terms after smoothing.
The right-hand side charges fixed profile norms and the barrier, not
the smoothing scale or a seventh perturbation jet. -/
theorem repo_residual_sum_under_barrier
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ 6 → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    {T : ℝ} (hT : ∀ β, β.length ≤ 6 → ‖W β‖^2 ≤ T)
    (hF : ∀ β ∈ positiveWords (Fin 3), MemLp (cylinderJet ax β f) 2 volume)
    (V : Cylinder3 p q → E)
    (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x)
    (hVs : ContDiff ℝ ∞ (V ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (hAm : ∀ j, AEStronglyMeasurable (A j ∘ V) volume)
    (K : Fin 3 → ℝ≥0) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (α : List (Fin 3)) (hFj : ∀ j, MemLp (cylinderJet ax (j::α) f) 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j x, ‖cylinderTransportRemainder j α (A j) V x‖ ≤
      C * ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β V x‖) :
    ∃ hR : ∀ j, MemLp (cylinderTransportRemainder j α (A j) V) 2 volume,
      ‖-(∑ j, repoKernelCLM hr i hp hq
        (coefficientLp (A j ∘ V) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x))
          ((hFj j).toLp _) + (hR j).toLp _))‖ ≤
      ∑ j : Fin 3, ((K j : ℝ) * ‖(hFj j).toLp _‖ +
        C * ∑ β ∈ positiveWords (Fin 3),
          ((eLpNorm (cylinderJet ax β f) 2 volume).toReal + (1+T))) := by
  classical
  let hR j := repo_residual_memLp_of_envelope hr i hp hq f u hf hu U hU W hW hF V hV hVs
    (A j) (hAs j) j α (h j)
  refine ⟨hR, ?_⟩
  rw [norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (repo_residual_direction_norm hr i hp hq f u hf hu U hU W hW hF V hV
    (A j) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x)) j α (hFj j)
    (hR j) hC (h j)).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hC
  apply Finset.sum_le_sum
  intro β hb
  apply add_le_add_left
  have hβ := hT β (mem_positiveWords.mp hb).2
  nlinarith [sq_nonneg (‖W β‖ - 1)]

theorem repo_residual_sum_under_norm_bound
    (m : ℕ)
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    {M : ℝ} (hT : ∀ β, β.length ≤ m → ‖W β‖ ≤ M)
    (hF : ∀ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), MemLp (cylinderJet ax β f) 2 volume)
    (V : Cylinder3 p q → E)
    (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x)
    (hVs : ContDiff ℝ ∞ (V ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (hAm : ∀ j, AEStronglyMeasurable (A j ∘ V) volume)
    (K : Fin 3 → ℝ≥0) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (α : List (Fin 3)) (hFj : ∀ j, MemLp (cylinderJet ax (j::α) f) 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ j x, ‖cylinderTransportRemainder j α (A j) V x‖ ≤
      C * ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), ‖cylinderJet ax β V x‖) :
    ∃ hR : ∀ j, MemLp (cylinderTransportRemainder j α (A j) V) 2 volume,
      ‖-(∑ j, repoKernelCLM hr i hp hq
        (coefficientLp (A j ∘ V) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x))
          ((hFj j).toLp _) + (hR j).toLp _))‖ ≤
      ∑ j : Fin 3, ((K j : ℝ) * ‖(hFj j).toLp _‖ +
        C * ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []),
          ((eLpNorm (cylinderJet ax β f) 2 volume).toReal + M)) := by
  classical
  let hR j := repo_residual_memLp_of_envelope_all m hr i hp hq f u hf hu U hU W hW hF V hV hVs
    (A j) (hAs j) j α (h j)
  refine ⟨hR, ?_⟩
  rw [norm_neg]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (repo_residual_direction_norm_all m hr i hp hq f u hf hu U hU W hW hF V hV
    (A j) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x)) j α (hFj j)
    (hR j) hC (h j)).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hC
  apply Finset.sum_le_sum
  intro β hb
  apply add_le_add_left
  exact hT β (StripNorm.mem_words.mp (Finset.mem_filter.mp hb).1)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_residual_sum_under_barrier

#print axioms Cusp.LocalConstruction.repo_residual_sum_under_norm_bound
