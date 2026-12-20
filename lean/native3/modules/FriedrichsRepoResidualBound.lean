import FriedrichsRepoActualPositive
import FriedrichsRemainderReal
import FriedrichsUniformRemainderPointwise

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem repo_residual_direction_norm
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ 6 → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (hF : ∀ β ∈ positiveWords (Fin 3), MemLp (cylinderJet ax β f) 2 volume)
    (V : Cylinder3 p q → E)
    (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x)
    (A : E → E →L[ℝ] E) (hA : AEStronglyMeasurable (A ∘ V) volume)
    {K : ℝ} (hK : ∀ᵐ x ∂volume, ‖A (V x)‖ ≤ K)
    (j : Fin 3) (α : List (Fin 3))
    (hFj : MemLp (cylinderJet ax (j::α) f) 2 volume)
    (hR : MemLp (cylinderTransportRemainder j α A V) 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hrm : ∀ x, ‖cylinderTransportRemainder j α A V x‖ ≤ C *
      ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β V x‖) :
    ‖repoKernelCLM hr i hp hq (coefficientLp (A ∘ V) hA hK (hFj.toLp _) + hR.toLp _)‖ ≤
      K * ‖hFj.toLp _‖ + C * ∑ β ∈ positiveWords (Fin 3), ((eLpNorm (cylinderJet ax β f) 2 volume).toReal + ‖W β‖) := by
  have hJ (β : List (Fin 3)) (hb : β ∈ positiveWords (Fin 3)) :
      MemLp (cylinderJet ax β V) 2 volume ∧
        (eLpNorm (cylinderJet ax β V) 2 volume).toReal ≤ (eLpNorm (cylinderJet ax β f) 2 volume).toReal + ‖W β‖ := by
    rw [hV]
    simpa only [Lp.norm_toLp] using repo_actual_state_positive_jet hr i hp hq f u hf hu U hU W 6 hW β
      (mem_positiveWords.mp hb).2 (hF β hb)
  have hr' := lp_norm_le_positive_jet_sum (positiveWords (Fin 3))
    (fun β => cylinderJet ax β V) (fun β hb => (hJ β hb).1) hR hC
    (Filter.Eventually.of_forall hrm)
  have hr'' := hr'.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun β hb => (hJ β hb).2)) hC)
  exact (repoKernelCLM_contraction hr i hp hq _).trans
    ((norm_add_le _ _).trans (add_le_add (coefficientLp_norm _ _ _ _) hr''))

theorem repo_residual_direction_norm_all
    (m : ℕ)
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (hF : ∀ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), MemLp (cylinderJet ax β f) 2 volume)
    (V : Cylinder3 p q → E)
    (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x)
    (A : E → E →L[ℝ] E) (hA : AEStronglyMeasurable (A ∘ V) volume)
    {K : ℝ} (hK : ∀ᵐ x ∂volume, ‖A (V x)‖ ≤ K)
    (j : Fin 3) (α : List (Fin 3))
    (hFj : MemLp (cylinderJet ax (j::α) f) 2 volume)
    (hR : MemLp (cylinderTransportRemainder j α A V) 2 volume)
    {C : ℝ} (hC : 0 ≤ C)
    (hrm : ∀ x, ‖cylinderTransportRemainder j α A V x‖ ≤ C *
      ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), ‖cylinderJet ax β V x‖) :
    ‖repoKernelCLM hr i hp hq (coefficientLp (A ∘ V) hA hK (hFj.toLp _) + hR.toLp _)‖ ≤
      K * ‖hFj.toLp _‖ + C * ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), ((eLpNorm (cylinderJet ax β f) 2 volume).toReal + ‖W β‖) := by
  have hJ (β : List (Fin 3)) (hb : β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ [])) :
      MemLp (cylinderJet ax β V) 2 volume ∧
        (eLpNorm (cylinderJet ax β V) 2 volume).toReal ≤ (eLpNorm (cylinderJet ax β f) 2 volume).toReal + ‖W β‖ := by
    rw [hV]
    simpa only [Lp.norm_toLp] using repo_actual_state_positive_jet hr i hp hq f u hf hu U hU W m hW β
      (StripNorm.mem_words.mp (Finset.mem_filter.mp hb).1) (hF β hb)
  have hr' := lp_norm_le_positive_jet_sum (((StripNorm.words (Fin 3) m).filter fun β => β ≠ []))
    (fun β => cylinderJet ax β V) (fun β hb => (hJ β hb).1) hR hC
    (Filter.Eventually.of_forall hrm)
  have hr'' := hr'.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun β hb => (hJ β hb).2)) hC)
  exact (repoKernelCLM_contraction hr i hp hq _).trans
    ((norm_add_le _ _).trans (add_le_add (coefficientLp_norm _ _ _ _) hr''))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_residual_direction_norm

#print axioms Cusp.LocalConstruction.repo_residual_direction_norm_all
