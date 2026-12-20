import RegComm

namespace Cusp.LocalConstruction
open Cusp.Entry Cusp.Chain Cusp.Reg Set
open scoped ContDiff
noncomputable section

variable {I κ D E : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem spatial_word_constant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : κ → D) (a : F) (β : List κ) (hβ : β ≠ []) :
    mixed e β (fun _ => a) = fun _ => 0 := by
  induction β generalizing a with
  | nil => exact False.elim (hβ rfl)
  | cons j β ih =>
    rw [mixed_cons]
    have eq : directional e j (fun _ => a) = fun _ => 0 := by
      funext y
      simp [directional]
    rw [eq]
    cases β with
    | nil => rfl
    | cons j β => exact ih 0 (by simp)

private theorem remTerm_zero (e : κ → D) (α : List κ) (a : D → E →L[ℝ] E) (z : D) :
    remTerm e α a (fun _ => 0) z = 0 := by
  by_cases h : α = []
  · simpa [h] using rem_nil e a (fun _ => 0) z
  · unfold remTerm
    have h₀ : (fun p => a p (0 : E)) = fun _ => 0 := by funext p; exact map_zero _
    rw [h₀, spatial_word_constant e 0 α h, map_zero, sub_self]

variable [DecidableEq κ]

/-- At each sample freeze the comparison at the value of the state at
that sample. The pointwise error envelope contains only nonempty jets,
not the generally nonintegrable zeroth-order background. -/
theorem frozen_transport_remainder
    (e : κ → D) (t j : κ) (hj : j ≠ t)
    (x : I → D) (V : I → D → E) (δ : I → ℝ) {Λ : ℝ}
    (hV : ∀ i, ContDiffAt ℝ ∞ (V i) (x i))
    (hlow : ∀ i (β : List κ), t ∉ β → β.length ≤ 3 → ‖mixed e β (V i) (x i)‖ ≤ Λ)
    (hjet : ∀ i (β : List κ), t ∉ β → β ≠ [] → β.length ≤ 6 →
      ‖mixed e β (V i) (x i)‖ ≤ |δ i|)
    (K : Set E) (hK : IsCompact K) (hrange : ∀ i, V i (x i) ∈ K)
    (A : E → E →L[ℝ] E) (hA : ∀ a ∈ K, ContDiffAt ℝ ∞ A a)
    (α : List κ) (hα : α.length ≤ 6) (ht : t ∉ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖remTerm e α (A ∘ V i) (directional e j (V i)) (x i)‖ ≤ C * |δ i| := by
  let V₀ := fun i (_ : D) => V i (x i)
  have hv : Jet e t x x δ 3 0 6 0 V V₀ := by
    refine ⟨hV, fun _ => contDiffAt_const, ?_⟩
    intro β hb hct
    have hbt : t ∉ β := List.count_eq_zero.mp (Nat.eq_zero_of_le_zero hct)
    refine ⟨max Λ 1, by positivity, ?_⟩
    intro i
    by_cases hn : β = []
    · subst β
      refine ⟨(hlow i [] (by simp) (by simp)).trans (le_max_left _ _),
        fun _ => (hlow i [] (by simp) (by simp)).trans (le_max_left _ _), ?_⟩
      change ‖V i (x i) - V i (x i)‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · have he : mixed e β (V₀ i) = fun _ => 0 := spatial_word_constant e _ β hn
      change ‖mixed e β (V₀ i) (x i)‖ ≤ _ ∧
        (0 + β.length ≤ 3 → ‖mixed e β (V i) (x i)‖ ≤ _) ∧
        ‖mixed e β (V i) (x i) - mixed e β (V₀ i) (x i)‖ ≤ _
      rw [he]
      refine ⟨by simp, fun h => (hlow i β hbt (by simpa using h)).trans (le_max_left _ _), ?_⟩
      rw [sub_zero]
      exact (hjet i β hbt hn hb).trans
        (le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _))
  have hg : Jet e t x x δ 3 1 5 0
      (fun i => directional e j (V i)) (fun _ _ => 0) := by
    have hh := hv.dir j (show fee t j ≤ 0 by simp [fee, hj])
    have hz (i : I) : directional e j (V₀ i) =ᶠ[nhds (x i)] (fun _ => 0) :=
      Filter.Eventually.of_forall (fun z => by simp [V₀, directional])
    simpa only [Nat.zero_add, Nat.zero_sub] using hh.congr (fun _ => Filter.EventuallyEq.rfl) hz
  have ha := hv.comp (G := A) (by decide) hK hrange hrange hA
  obtain ⟨C, hC, hh⟩ := rem_control (K := 2) (n := 5) ha hg (by decide) hα ht
  refine ⟨C, hC, fun i => ?_⟩
  have he := (hh i).2.2
  change ‖remTerm e α (A ∘ V i) (directional e j (V i)) (x i) -
    remTerm e α (A ∘ V₀ i) (fun _ => 0) (x i)‖ ≤ C * |δ i| at he
  rw [remTerm_zero, sub_zero] at he
  exact he

/-- Tame spatial transport remainder with variable high order. -/
theorem frozen_transport_remainder_tame
    (ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkl : k ≤ 2*ℓ)
    (e : κ → D) (t j : κ) (hj : j ≠ t)
    (x : I → D) (V : I → D → E) (δ : I → ℝ) {Λ : ℝ}
    (hV : ∀ i, ContDiffAt ℝ ∞ (V i) (x i))
    (hlow : ∀ i (β : List κ), t ∉ β → β.length ≤ ℓ → ‖mixed e β (V i) (x i)‖ ≤ Λ)
    (hjet : ∀ i (β : List κ), t ∉ β → β ≠ [] → β.length ≤ k →
      ‖mixed e β (V i) (x i)‖ ≤ |δ i|)
    (K : Set E) (hK : IsCompact K) (hrange : ∀ i, V i (x i) ∈ K)
    (A : E → E →L[ℝ] E) (hA : ∀ a ∈ K, ContDiffAt ℝ ∞ A a)
    (α : List κ) (hα : α.length ≤ k) (ht : t ∉ α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      ‖remTerm e α (A ∘ V i) (directional e j (V i)) (x i)‖ ≤ C * |δ i| := by
  let V₀ := fun i (_ : D) => V i (x i)
  have hv : Jet e t x x δ ℓ 0 k 0 V V₀ := by
    refine ⟨hV, fun _ => contDiffAt_const, ?_⟩
    intro β hb hct
    have hbt : t ∉ β := List.count_eq_zero.mp (Nat.eq_zero_of_le_zero hct)
    refine ⟨max Λ 1, by positivity, ?_⟩
    intro i
    by_cases hn : β = []
    · subst β
      refine ⟨(hlow i [] (by simp) (by simp)).trans (le_max_left _ _),
        fun _ => (hlow i [] (by simp) (by simp)).trans (le_max_left _ _), ?_⟩
      change ‖V i (x i) - V i (x i)‖ ≤ _
      rw [sub_self, norm_zero]
      positivity
    · have he : mixed e β (V₀ i) = fun _ => 0 := spatial_word_constant e _ β hn
      change ‖mixed e β (V₀ i) (x i)‖ ≤ _ ∧
        (0 + β.length ≤ ℓ → ‖mixed e β (V i) (x i)‖ ≤ _) ∧
        ‖mixed e β (V i) (x i) - mixed e β (V₀ i) (x i)‖ ≤ _
      rw [he]
      refine ⟨by simp, fun h => (hlow i β hbt (by simpa using h)).trans (le_max_left _ _), ?_⟩
      rw [sub_zero]
      exact (hjet i β hbt hn hb).trans
        (le_mul_of_one_le_left (abs_nonneg _) (le_max_right _ _))
  have hg : Jet e t x x δ ℓ 1 (k-1) 0
      (fun i => directional e j (V i)) (fun _ _ => 0) := by
    have hv' : Jet e t x x δ ℓ 0 (k-1+1) 0 V V₀ := by
      rwa [show k-1+1=k by omega]
    have hh := hv'.dir j (show fee t j ≤ 0 by simp [fee, hj])
    have hz (i : I) : directional e j (V₀ i) =ᶠ[nhds (x i)] (fun _ => 0) :=
      Filter.Eventually.of_forall (fun z => by simp [V₀, directional])
    simpa only [Nat.zero_add, Nat.zero_sub] using hh.congr (fun _ => Filter.EventuallyEq.rfl) hz
  have ha := hv.comp (G := A) (by omega) hK hrange hrange hA
  have hℓe : ℓ-1+1 = ℓ := by omega
  have hk' : k-1+1 = k := by omega
  have ha' : Jet e t x x δ (ℓ-1+1) 0 (k-1+1) 0
      (fun i => A ∘ V i) (fun i => A ∘ V₀ i) := by simpa only [hℓe,hk'] using ha
  have hg' : Jet e t x x δ (ℓ-1+1) 1 (k-1) 0
      (fun i => directional e j (V i)) (fun _ _ => 0) := by simpa only [hℓe] using hg
  obtain ⟨C, hC, hh⟩ := rem_control (K := ℓ-1) (n := k-1) ha' hg' (by omega)
    (by omega : α.length ≤ k-1+1) ht
  refine ⟨C, hC, fun i => ?_⟩
  have he := (hh i).2.2
  change ‖remTerm e α (A ∘ V i) (directional e j (V i)) (x i) -
    remTerm e α (A ∘ V₀ i) (fun _ => 0) (x i)‖ ≤ C * |δ i| at he
  rw [remTerm_zero, sub_zero] at he
  exact he

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.frozen_transport_remainder

#print axioms Cusp.LocalConstruction.frozen_transport_remainder_tame
