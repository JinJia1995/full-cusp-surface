import FriedrichsFrozenRemainder

namespace Cusp.LocalConstruction
open Cusp.Chain Cusp.Reg Set
open scoped ContDiff
noncomputable section

variable {I κ D E : Type*} [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [DecidableEq κ] in
private theorem spatial_word_of_not_mem_none (β : List (Option κ)) (h : none ∉ β) :
    ∃ a : List κ, β = a.map some := by
  induction β with
  | nil => exact ⟨[], rfl⟩
  | cons i β ih =>
    have hn : none ∉ β := fun q => h (List.mem_cons_of_mem _ q)
    obtain ⟨a, ha⟩ := ih hn
    cases i with
    | none => exact False.elim (h List.mem_cons_self)
    | some j => exact ⟨j::a, by simp [ha]⟩

omit [DecidableEq κ] in
theorem mixed_spatial_word_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : κ → D) (β : List κ) (g : D → F) :
    mixed (fun a : Option κ => a.elim 0 e) (β.map some) g = mixed e β g := by
  induction β generalizing g with
  | nil => rfl
  | cons i β ih =>
    rw [List.map_cons, mixed_cons, mixed_cons]
    exact ih _

/-- Order-six commutator bound using ordinary spatial derivative words.
The same constant applies jointly across all samples, including time
and smoothing parameters encoded in the sample index. -/
theorem pure_spatial_transport_remainder
    (e : κ → D) (j : κ)
    (x : I → D) (V : I → D → E) (δ : I → ℝ) {Λ : ℝ}
    (hV : ∀ i, ContDiffAt ℝ ∞ (V i) (x i))
    (hlow : ∀ i (β : List κ), β.length ≤ 3 → ‖mixed e β (V i) (x i)‖ ≤ Λ)
    (hjet : ∀ i (β : List κ), β ≠ [] → β.length ≤ 6 →
      ‖mixed e β (V i) (x i)‖ ≤ |δ i|)
    (K : Set E) (hK : IsCompact K) (hrange : ∀ i, V i (x i) ∈ K)
    (A : E → E →L[ℝ] E) (hA : ∀ a ∈ K, ContDiffAt ℝ ∞ A a)
    (α : List κ) (hα : α.length ≤ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖remTerm e α (A ∘ V i) (directional e j (V i)) (x i)‖ ≤ C * |δ i| := by
  let d := fun a : Option κ => a.elim (0 : D) e
  have hl i (β : List (Option κ)) (hb : none ∉ β) (hn : β.length ≤ 3) :
      ‖mixed d β (V i) (x i)‖ ≤ Λ := by
    obtain ⟨a, rfl⟩ := spatial_word_of_not_mem_none β hb
    rw [mixed_spatial_word_map e]
    exact hlow i a (by simpa using hn)
  have hh i (β : List (Option κ)) (hb : none ∉ β) (he : β ≠ []) (hn : β.length ≤ 6) :
      ‖mixed d β (V i) (x i)‖ ≤ |δ i| := by
    obtain ⟨a, rfl⟩ := spatial_word_of_not_mem_none β hb
    rw [mixed_spatial_word_map e]
    exact hjet i a (by simpa using he) (by simpa using hn)
  obtain ⟨C,hC,bound⟩ := frozen_transport_remainder d none (some j) (by simp) x V δ hV
    hl hh K hK hrange A hA (α.map some) (by simpa) (by simp)
  refine ⟨C,hC,fun i => ?_⟩
  have h := bound i
  unfold remTerm at h ⊢
  simp only [d, mixed_spatial_word_map e] at h
  exact h

/-- Variable-order tame remainder in spatial words. -/
theorem pure_spatial_transport_remainder_tame
    (ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkl : k ≤ 2*ℓ)
    (e : κ → D) (j : κ)
    (x : I → D) (V : I → D → E) (δ : I → ℝ) {Λ : ℝ}
    (hV : ∀ i, ContDiffAt ℝ ∞ (V i) (x i))
    (hlow : ∀ i (β : List κ), β.length ≤ ℓ → ‖mixed e β (V i) (x i)‖ ≤ Λ)
    (hjet : ∀ i (β : List κ), β ≠ [] → β.length ≤ k →
      ‖mixed e β (V i) (x i)‖ ≤ |δ i|)
    (K : Set E) (hK : IsCompact K) (hrange : ∀ i, V i (x i) ∈ K)
    (A : E → E →L[ℝ] E) (hA : ∀ a ∈ K, ContDiffAt ℝ ∞ A a)
    (α : List κ) (hα : α.length ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖remTerm e α (A ∘ V i) (directional e j (V i)) (x i)‖ ≤ C * |δ i| := by
  let d := fun a : Option κ => a.elim (0 : D) e
  have hl i (β : List (Option κ)) (hb : none ∉ β) (hn : β.length ≤ ℓ) :
      ‖mixed d β (V i) (x i)‖ ≤ Λ := by
    obtain ⟨a, rfl⟩ := spatial_word_of_not_mem_none β hb
    rw [mixed_spatial_word_map e]
    exact hlow i a (by simpa using hn)
  have hh i (β : List (Option κ)) (hb : none ∉ β) (he : β ≠ []) (hn : β.length ≤ k) :
      ‖mixed d β (V i) (x i)‖ ≤ |δ i| := by
    obtain ⟨a, rfl⟩ := spatial_word_of_not_mem_none β hb
    rw [mixed_spatial_word_map e]
    exact hjet i a (by simpa using he) (by simpa using hn)
  obtain ⟨C,hC,bound⟩ := frozen_transport_remainder_tame ℓ k hk hℓ hkl d none (some j) (by simp) x V δ hV
    hl hh K hK hrange A hA (α.map some) (by simpa) (by simp)
  refine ⟨C,hC,fun i => ?_⟩
  have h := bound i
  unfold remTerm at h ⊢
  simp only [d, mixed_spatial_word_map e] at h
  exact h

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.pure_spatial_transport_remainder

#print axioms Cusp.LocalConstruction.pure_spatial_transport_remainder_tame
