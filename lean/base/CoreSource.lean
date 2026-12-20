import Rough
import CoreProduct

/-!
# The commuted source with the spacing retained

In a product split the derivative already present on the state may
increase its time count by one. This requires a separate estimate only
when the state keeps the entire order. The remaining derivative then
hits the coefficient in a spatial direction. Terms involving the fixed
reference are handled directly by composition at their own order.
-/

namespace Cusp.Composition
open MeasureTheory Slice Chain Weights RowBound
open scoped ContDiff

variable {ι : Type*} [DecidableEq ι]

theorem core_split {a b α : List ι} (hab : (a,b) ∈ Commutator.splits 1 α)
    (t k : ι) :
    ((k :: b).count t ≤ α.count t ∨ (k :: b).length < α.length) ∨
      (k = t ∧ ∃ i, i ≠ t ∧ a = [i] ∧ b.length + 1 = α.length ∧ b.count t = α.count t) := by
  have ho := (Commutator.order_of_split hab).2
  have ht := Commutator.count_of_split hab t
  by_cases hk : k = t
  · subst k
    by_cases h : (t :: b).count t ≤ α.count t ∨ (t :: b).length < α.length
    · exact Or.inl h
    simp only [List.count_cons_self, List.length_cons] at h
    have ha := (Commutator.order_of_split hab).1
    have hl : a.length = 1 := by omega
    have hc : a.count t = 0 := by omega
    refine Or.inr ⟨rfl,?_⟩
    cases a with
    | nil => simp at hl
    | cons i l =>
      have hn : i ≠ t := by
        intro hi
        subst i
        simp at hc
      have he : l = [] := by simpa using hl
      exact ⟨i,hn,by rw [he],by omega,by omega⟩
  · left
    left
    rw [List.count_cons_of_ne hk]
    omega

variable {T Ω τ E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [Fintype τ] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C B : ℝ}
  {A : τ → F → ℝ} {f : F → ℝ} {α : List ι}

theorem Data.core_control (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (exceptional : ∀ j, ν j = t → ∀ i, i ≠ t → ∀ β : List ι, β.length + 1 ≤ N →
      Control m P (Slice.weight P d (β.length+1) (β.count t))
        (fun s x => mixed e [i] (A j ∘ q s) (X s x) *
          mixed e (t :: β) ((Z j ∘ q s) - (Z j ∘ r s)) (X s x)))
    (hn : α.length ≤ N) :
    Control m P (Slice.weight P d α.length (α.count t))
      (fun s x => source e ν α A Z f (q s) (r s) (X s x)) := by
  let w := Slice.weight P d α.length (α.count t)
  have hw (s : T) : 0 ≤ w s := (Slice.positive P d α.length (α.count t) s).le
  have href : Control m P w (fun s x =>
      (∑ j, Commutator.terms (Commutator.directional e) 0 α ((A j ∘ q s) - (A j ∘ r s))
        (Commutator.directional e (ν j) (Z j ∘ r s))) (X s x)) := by
    refine control_row X (fun j s =>
      Commutator.terms (Commutator.directional e) 0 α ((A j ∘ q s) - (A j ∘ r s))
        (Commutator.directional e (ν j) (Z j ∘ r s))) hw ?_
    intro j
    refine control_terms e X 0 α (ν j) (fun s => (A j ∘ q s) - (A j ∘ r s))
      (fun s => Z j ∘ r s) hw ?_
    intro a b hab
    have ho := (Commutator.order_of_split hab).2
    have ht := Commutator.count_of_split hab t
    have hb : (ν j :: b).length ≤ N + 1 := by rw [List.length_cons]; omega
    have ha : a.length ≤ α.length := by omega
    have hc : a.count t ≤ α.count t := by omega
    have hle (s : T) : w s ≤ Slice.weight P d a.length (a.count t) s :=
      Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s)
        (b_mono (s₀ d) (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hc))
    refine ((h.control (hA j) (ha.trans hn)).relax hle).scale hB ?_
    intro s x
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (bg j _ hb s x) (norm_nonneg _)
  have comm : Control m P w (fun s x =>
      Difference.commutator e ν α (entries A (q s))
        (components Z (q s) - components Z (r s)) (X s x)) := by
    refine control_row X (fun j s =>
      Commutator.terms (Commutator.directional e) 1 α (A j ∘ q s)
        (Commutator.directional e (ν j) ((Z j ∘ q s) - (Z j ∘ r s)))) hw ?_
    intro j
    refine control_terms e X 1 α (ν j) (fun s => A j ∘ q s)
      (fun s => (Z j ∘ q s) - (Z j ∘ r s)) hw ?_
    intro a b hab
    rcases core_split hab t (ν j) with hcase | ⟨hk,i,hi,rfl,hl,hc⟩
    · obtain ⟨_,ha,hb,ht⟩ := Difference.commutator_orders hab t (ν j)
      have ho := (Commutator.order_of_split hab).2
      have hc := Commutator.count_of_split hab t
      exact h.core_attached (hA j) (Z j) hn ha (by omega) hb hcase
        (by rw [List.length_cons]; omega) (by rw [ht]; split <;> omega)
    · have he := exceptional j hk i hi b (hl.trans_le hn)
      rw [hl,hc] at he
      rw [hk]
      exact he
  refine (control_sub hw (control_sub hw (h.control hf hn) href) comm).of_eq ?_
  intro s x
  rw [source, Difference.error, expand_forcing e ν α (A := entries A (q s))
    (A₀ := entries A (r s)) (z₀ := components Z (r s))
    ((hf.comp (h.state s)).sub (hf.comp (h.ref s)))
    (fun j => ((hA j).comp (h.state s)).sub ((hA j).comp (h.ref s)))
    (fun j => (Z j).contDiff.comp (h.ref s))]
  rfl

theorem Data.core_all [Fintype ι] (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (exceptional : ∀ j, ν j = t → ∀ i, i ≠ t → ∀ β : List ι, β.length + 1 ≤ N →
      Control m P (Slice.weight P d (β.length+1) (β.count t))
        (fun s x => mixed e [i] (A j ∘ q s) (X s x) *
          mixed e (t :: β) ((Z j ∘ q s) - (Z j ∘ r s)) (X s x))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (source e ν α A Z f (q s) (r s) ∘ X s) ≤ L * P.F s := by
  refine uniform_words P.nonneg _ ?_
  intro α hn
  exact (h.core_control ν hA Z hf hB bg exceptional hn).estimate
    (fun s => (Slice.positive P d α.length (α.count t) s).le)
    (fun s => (source_smooth e ν α hA Z hf (h.state s) (h.ref s)).continuous.comp (h.cont s))

end Cusp.Composition
