import Short
import FineRow
import Principal

/-!
# Remainder before estimating any single derivative of a coefficient

At the top order, retain the whole first differential and the singleton
sum. Everything else gains a tenth of a power after removing the density.
This step uses no special form of the matrices in the graph equations.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι τ E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] [Fintype ι] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C B : ℝ} {α : List ι}
  {ν : τ → ι} {A : τ → F → ℝ} {Z : τ → F →L[ℝ] ℝ} {f : F → ℝ}

theorem Data.sharp (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (ba : ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ)) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (1/10))
      (fun s x => source e ν α A Z f (q s) (r s) (X s x) -
        full e ν α A Z f (q s) (r s) (X s x) - FineRow.single e ν α A Z (q s) (r s) (X s x)) := by
  have h₂ : 2 ≤ N := by
    have ht := top_threshold h.dim htop
    have hs : 0 ≤ s₀ d := by unfold s₀; positivity
    have : (2 : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hr := FineRow.control m P d N e t X ν α A Z f q r hn h₂ hA hf h.state h.ref
    (by
      intro j a b ha hb ht
      refine (h.short_coefficient (hA j) htop ha (ht.trans (Nat.le_succ _))).scale hB ?_
      intro s x
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (bg j b hb s x) (norm_nonneg _))
    (fun j _ _ ha hb ho ht => h.short_attached (hA j) (Z j) htop ha hb ho ht)
  have hp := h.principal ν hA Z hf hB ba dz (by omega) hn htop
  refine (hr.add hp (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le)).of_eq ?_
  intro s x
  rw [FineRow.high, Pi.sub_apply]
  abel

end
end Cusp.Composition
