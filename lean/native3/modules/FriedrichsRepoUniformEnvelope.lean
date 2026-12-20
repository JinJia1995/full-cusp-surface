import FriedrichsUniformRemainderPointwise
import FriedrichsRemainderLp

namespace Cusp.LocalConstruction
open Set Strip Cusp.Chain
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- One constant for all finite jet words and directions, uniform over
the entire family of actual smoothed states. -/
theorem cylinder_remainder_pointwise_uniform_all
    (V : S → Cylinder3 p q → E) (hV : ∀ s, ContDiff ℝ ∞ (V s ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (K : Set E) (hK : IsCompact K) (hVK : ∀ s x, V s x ∈ K)
    (Λ : ℝ) (hlow : ∀ s (β : List (Fin 3)), β.length ≤ 3 →
      ∀ x, ‖cylinderJet ax β (V s) x‖ ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 3) (α : List (Fin 3)), α.length ≤ 6 →
      ∀ s x, ‖cylinderTransportRemainder j α (A j) (V s) x‖ ≤
        C * ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β (V s) x‖ := by
  classical
  let w := StripNorm.words (Fin 3) 6
  have hh (j : Fin 3) (α : List (Fin 3)) :
      ∃ C : ℝ, 0 ≤ C ∧ (α ∈ w → ∀ s x, ‖cylinderTransportRemainder j α (A j) (V s) x‖ ≤
        C * ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β (V s) x‖) := by
    by_cases h : α ∈ w
    · obtain ⟨C,hC,hb⟩ := cylinder_remainder_pointwise_uniform V hV (A j) (hA j) K hK
        hVK Λ hlow j α (StripNorm.mem_words.mp h)
      exact ⟨C,hC,fun _ => hb⟩
    · exact ⟨0,le_rfl,fun hm => (h hm).elim⟩
  choose C hC hbound using hh
  refine ⟨∑ j : Fin 3, ∑ α ∈ w, C j α, Finset.sum_nonneg
    (fun j _ => Finset.sum_nonneg (fun α _ => hC j α)), ?_⟩
  intro j α ha s x
  have hw : α ∈ w := StripNorm.mem_words.mpr ha
  have hsmall : C j α ≤ ∑ j : Fin 3, ∑ α ∈ w, C j α :=
    (Finset.single_le_sum (f := C j) (fun a _ => hC j a) hw).trans
      (Finset.single_le_sum (f := fun i : Fin 3 => ∑ a ∈ w, C i a)
        (fun i _ => Finset.sum_nonneg (fun a _ => hC i a)) (Finset.mem_univ j))
  exact (hbound j α hw s x).trans (mul_le_mul_of_nonneg_right hsmall
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem cylinder_remainder_pointwise_tame_all
    (ℓ m : ℕ) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) (hml : m ≤ 2*ℓ)
    (V : S → Cylinder3 p q → E) (hV : ∀ s, ContDiff ℝ ∞ (V s ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (hA : ∀ j, ContDiff ℝ ∞ (A j))
    (K : Set E) (hK : IsCompact K) (hVK : ∀ s x, V s x ∈ K)
    (Λ : ℝ) (hlow : ∀ s (β : List (Fin 3)), β.length ≤ ℓ →
      ∀ x, ‖cylinderJet ax β (V s) x‖ ≤ Λ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 3) (α : List (Fin 3)), α.length ≤ m →
      ∀ s x, ‖cylinderTransportRemainder j α (A j) (V s) x‖ ≤
        C * ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), ‖cylinderJet ax β (V s) x‖ := by
  classical
  let w := StripNorm.words (Fin 3) m
  have hh (j : Fin 3) (α : List (Fin 3)) :
      ∃ C : ℝ, 0 ≤ C ∧ (α ∈ w → ∀ s x, ‖cylinderTransportRemainder j α (A j) (V s) x‖ ≤
        C * ∑ β ∈ ((StripNorm.words (Fin 3) m).filter fun β => β ≠ []), ‖cylinderJet ax β (V s) x‖) := by
    by_cases h : α ∈ w
    · obtain ⟨C,hC,hb⟩ := cylinder_remainder_pointwise_tame ℓ m hm hℓ hml V hV (A j) (hA j) K hK
        hVK Λ hlow j α (StripNorm.mem_words.mp h)
      exact ⟨C,hC,fun _ => hb⟩
    · exact ⟨0,le_rfl,fun hm => (h hm).elim⟩
  choose C hC hbound using hh
  refine ⟨∑ j : Fin 3, ∑ α ∈ w, C j α, Finset.sum_nonneg
    (fun j _ => Finset.sum_nonneg (fun α _ => hC j α)), ?_⟩
  intro j α ha s x
  have hw : α ∈ w := StripNorm.mem_words.mpr ha
  have hsmall : C j α ≤ ∑ j : Fin 3, ∑ α ∈ w, C j α :=
    (Finset.single_le_sum (f := C j) (fun a _ => hC j a) hw).trans
      (Finset.single_le_sum (f := fun i : Fin 3 => ∑ a ∈ w, C i a)
        (fun i _ => Finset.sum_nonneg (fun a _ => hC i a)) (Finset.mem_univ j))
  exact (hbound j α hw s x).trans (mul_le_mul_of_nonneg_right hsmall
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_remainder_pointwise_uniform_all

#print axioms Cusp.LocalConstruction.cylinder_remainder_pointwise_tame_all
