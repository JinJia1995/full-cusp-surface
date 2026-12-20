import FriedrichsRepoActualLow
import FriedrichsRepoResidualBound

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff ENNReal InnerProductSpace
noncomputable section

set_option maxRecDepth 1500
set_option maxHeartbeats 600000
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem repo_six_norms_under_barrier
    (W : List (Fin 3) → L2Cylinder p q E)
    (S : L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
    {c M : ℝ} (hc : 0 < c) (hCo : ∀ v, c * ‖v‖^2 ≤ ⟪S v,v⟫_ℝ)
    (hE : (∑ β ∈ StripNorm.words (Fin 3) 6, ⟪S (W β),W β⟫_ℝ) ≤ c*M) :
    (∑ β ∈ StripNorm.words (Fin 3) 6, ‖W β‖^2) ≤ M ∧
    ∀ β, β.length ≤ 6 → ‖W β‖^2 ≤ M := by
  have hSum : c * (∑ β ∈ StripNorm.words (Fin 3) 6, ‖W β‖^2) ≤ c*M := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum (fun β _ => hCo (W β))).trans hE
  have h := le_of_mul_le_mul_left hSum hc
  refine ⟨h, fun β hβ => ?_⟩
  exact (Finset.single_le_sum (f := fun b => ‖W b‖^2) (fun _ _ => sq_nonneg _)
    (StripNorm.mem_words.mpr hβ)).trans h

private theorem memLp_of_norm_envelope {X F I : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} (s : Finset I) (J : I → X → F)
    (hJ : ∀ a ∈ s, MemLp (J a) 2 μ) (R : X → F) (hR : AEStronglyMeasurable R μ)
    {C : ℝ} (h : ∀ x, ‖R x‖ ≤ C * ∑ a ∈ s, ‖J a x‖) : MemLp R 2 μ := by
  have hEnv : MemLp (fun x => ∑ a ∈ s, ‖J a x‖) 2 μ := by
    have he : (fun x => ∑ a ∈ s, ‖J a x‖) = ∑ a ∈ s, fun x => ‖J a x‖ := by
      funext x
      simp only [Finset.sum_apply]
    rw [he]
    exact memLp_finset_sum' s (fun a ha => (hJ a ha).norm)
  apply hEnv.of_le_mul hR
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] using h x

/-- L² membership of the actual remainder follows from the positive-jet
envelope and does not require the unregularized seventh jet. -/
theorem repo_residual_memLp_of_envelope
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ 6 → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (hF : ∀ β ∈ positiveWords (Fin 3), MemLp (cylinderJet ax β f) 2 volume)
    (V : Cylinder3 p q → E)
    (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x)
    (hVs : ContDiff ℝ ∞ (V ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (j : Fin 3) (α : List (Fin 3)) {C : ℝ}
    (hrm : ∀ x, ‖cylinderTransportRemainder j α A V x‖ ≤ C *
      ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β V x‖) :
    MemLp (cylinderTransportRemainder j α A V) 2 volume := by
  have hJL β (hb : β ∈ positiveWords (Fin 3)) :
      MemLp (cylinderJet ax β V) 2 volume := by
    rw [hV]
    exact (repo_actual_state_positive_jet hr i hp hq f u hf hu U hU W 6 hW β
      (mem_positiveWords.mp hb).2 (hF β hb)).1
  exact memLp_of_norm_envelope (positiveWords (Fin 3)) (fun β => cylinderJet ax β V)
    hJL _ (measurable_cylinderTransportRemainder j α A hA V hVs).aestronglyMeasurable hrm

theorem repo_residual_memLp_of_envelope_all
    (m : ℕ)
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (W : List (Fin 3) → L2Cylinder p q E)
    (hW : ∀ β, β.length ≤ m → (⇑(W β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (hF : ∀ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), MemLp (cylinderJet ax β f) 2 volume)
    (V : Cylinder3 p q → E)
    (hV : V = fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x)
    (hVs : ContDiff ℝ ∞ (V ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (j : Fin 3) (α : List (Fin 3)) {C : ℝ}
    (hrm : ∀ x, ‖cylinderTransportRemainder j α A V x‖ ≤ C *
      ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), ‖cylinderJet ax β V x‖) :
    MemLp (cylinderTransportRemainder j α A V) 2 volume := by
  have hJL β (hb : β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ [])) :
      MemLp (cylinderJet ax β V) 2 volume := by
    rw [hV]
    exact (repo_actual_state_positive_jet hr i hp hq f u hf hu U hU W m hW β
      (StripNorm.mem_words.mp (Finset.mem_filter.mp hb).1) (hF β hb)).1
  exact memLp_of_norm_envelope (((StripNorm.words (Fin 3) m).filter fun β => β ≠ [])) (fun β => cylinderJet ax β V)
    hJL _ (measurable_cylinderTransportRemainder j α A hA V hVs).aestronglyMeasurable hrm

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_six_norms_under_barrier
#print axioms Cusp.LocalConstruction.repo_residual_memLp_of_envelope

#print axioms Cusp.LocalConstruction.repo_residual_memLp_of_envelope_all
