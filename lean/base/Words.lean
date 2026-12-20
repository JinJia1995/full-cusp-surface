import Assemble

/-!
# Choosing the constants before the derivative index

The entries of a word need not be sorted. Encoding every word by its
length and its ordered slots gives a finite indexing type at fixed N.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T ι : Type*} [Fintype ι] {N : ℕ}

abbrev Words (ι : Type*) (N : ℕ) := Σ k : Fin (N+1), Fin k.val → ι

theorem uniform_words {B : T → ℝ} (hB : ∀ s, 0 ≤ B s)
    (V : List ι → T → ℝ)
    (h : ∀ α : List ι, α.length ≤ N → ∃ L : ℝ, 0 ≤ L ∧ ∀ s, V α s ≤ L * B s) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s, V α s ≤ L * B s := by
  classical
  have hi (a : Words ι N) := h (unpack a.2)
    (by rw [length_unpack]; exact Nat.le_of_lt_succ a.1.isLt)
  choose c hc he using hi
  refine ⟨∑ a, c a, Finset.sum_nonneg (fun a _ => hc a), ?_⟩
  intro α hn s
  let a : Words ι N := ⟨⟨α.length, Nat.lt_succ_of_le hn⟩,slots α⟩
  have ha : unpack a.2 = α := unpack_slots α
  have hv := he a s
  rw [ha] at hv
  exact hv.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := c) (fun i _ => hc i) (Finset.mem_univ a)) (hB s))

variable {Ω E F G : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C : ℝ} {f : F → G}

/-- Estimate (composition) with a single constant, independent of the
slice, the order and the number of time derivatives. -/
theorem Data.uniform (h : Data m P d N e t X q r K C) (hf : ContDiff ℝ ∞ f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (fun z => mixed e α ((f ∘ q s) - (f ∘ r s)) (X s z)) ≤
          L * P.F s :=
  uniform_words P.nonneg _ (fun _ hn => h.estimate hf hn)

end
end Cusp.Composition
