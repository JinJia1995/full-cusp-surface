import Collar

/-!
# Separating the highest order in the cutoff comparison

Every derivative word belongs to exactly one of the two families.
For a word of length N we use the common order N in the time exponent.
Below N we use the actual length. In either case the multiplier in the
integrated argument is precisely the square of the derivative weight.
-/

namespace Cusp.StripNorm

open Slice
noncomputable section

def topWords (κ : Type*) [DecidableEq κ] [Fintype κ] (N : ℕ) : Finset (List κ) :=
  (words κ N).filter fun α => α.length = N

def lowWords (κ : Type*) [DecidableEq κ] [Fintype κ] (N : ℕ) : Finset (List κ) :=
  (words κ N).filter fun α => α.length ≠ N

variable {κ Ω T : Type*} [DecidableEq κ] [Fintype κ] {N : ℕ} {α : List κ}

@[simp] theorem mem_topWords : α ∈ topWords κ N ↔ α.length = N := by
  rw [topWords, Finset.mem_filter, mem_words]
  exact ⟨And.right, fun h => ⟨h.le, h⟩⟩

@[simp] theorem mem_lowWords : α ∈ lowWords κ N ↔ α.length < N := by
  rw [lowWords, Finset.mem_filter, mem_words]
  exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le, h.ne⟩⟩

variable [TopologicalSpace Ω]

omit [Fintype κ] [DecidableEq κ] in
theorem squared_weight (P : Family T Ω) (d n p : ℕ) (s : T) :
    P.μ s ^ (2 * Bootstrap.exponent d n p) = Slice.weight P d n p s ^ 2 := by
  unfold Slice.weight Weights.ρ Bootstrap.exponent
  rw [two_mul, Real.rpow_add (P.pos s), pow_two]

variable {a b τ : ℝ} {χ : Ω → ℝ} {test : List κ → Ω → ℝ}
  {f g : List κ → Spatial.Density Ω a b}

/-- Assemble the two families using just their individual values at τ.
No relation between their derivatives is needed for this identity. -/
theorem split_orders (P : Family T Ω) (d N : ℕ) (t : κ) (s : T)
    (hf : ∀ α : List κ, α.length = N → ∀ z, (f α).val τ z = χ z ^ 2 * test α z)
    (hg : ∀ α : List κ, α.length < N → ∀ z, (g α).val τ z = χ z ^ 2 * test α z) :
    ∀ z, Orders.combine (topWords κ N) (fun α => Bootstrap.exponent d N (α.count t))
        (P.μ s) (fun α => (f α).val τ) z +
      Orders.combine (lowWords κ N) (fun α => Bootstrap.exponent d α.length (α.count t))
        (P.μ s) (fun α => (g α).val τ) z =
      χ z ^ 2 * ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 * test α z := by
  intro z
  unfold Orders.combine
  rw [← Finset.sum_filter_add_sum_filter_not (words κ N) (fun α => α.length = N),
    mul_add, Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro α hα
    have hn := mem_topWords.mp hα
    dsimp only
    rw [hf α hn z, squared_weight, hn, mul_left_comm]
  · intro α hα
    dsimp only
    rw [hg α (mem_lowWords.mp hα) z, squared_weight, mul_left_comm]

end
end Cusp.StripNorm
