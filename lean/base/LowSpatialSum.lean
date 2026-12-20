import VolumeSum
import OtherRows

/-!
# Summing signed boundary contributions below the last order

For each word, first multiply its integral estimate by the nonnegative
weight. The upper bound is nonnegative, so the weight can then be
discarded on that side even when the integral itself is negative.
The resulting term can be included in the integrated state remainder.
-/

namespace Cusp.StripNorm
open MeasureTheory LowTest Weights
noncomputable section

variable {κ Ω : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {m : Measure Ω}

theorem low_sum_boundary (d N : ℕ) (t : κ) {ρ D ε : ℝ}
    (hρ : 0 < ρ) (h1 : ρ ≤ 1) (hD : 0 ≤ D) (f : List κ → Ω → ℝ)
    (h : ∀ α : List κ, α.length ≤ N → Integrable (f α) m ∧
      (∫ z, f α z ∂m) ≤ D * ε ^ 2) :
    Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ
      (fun α => f α z)) m ∧
    (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (fun α => f α z) ∂m) ≤
      ((lowWords κ N).card : ℝ) * D * ε ^ 2 := by
  have hi (α : List κ) (ha : α ∈ lowWords κ N) := (h α (mem_lowWords.mp ha).le).1
  refine ⟨Orders.int_combine m (lowWords κ N) (lowPower d t) ρ hi, ?_⟩
  change (∫ z, Orders.combine (lowWords κ N) (lowPower d t) ρ f z ∂m) ≤ _
  rw [Orders.integral_combine m _ _ _ hi, Orders.weighted]
  have hb (α : List κ) (ha : α ∈ lowWords κ N) :
      ρ ^ (2 * lowPower d t α) * (∫ z, f α z ∂m) ≤ D * ε ^ 2 := by
    have hp : 0 ≤ lowPower d t α := b_nonneg _ _ _
    have hw := Real.rpow_le_one hρ.le h1 (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hp)
    exact (mul_le_mul_of_nonneg_left (h α (mem_lowWords.mp ha).le).2
      (Real.rpow_nonneg hρ.le _)).trans
        (mul_le_of_le_one_left (mul_nonneg hD (sq_nonneg ε)) hw)
  refine (Finset.sum_le_sum hb).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

variable {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Coercive.Family T E} {t : κ} {d N : ℕ} {ρ A G U₁ W₁ W₂ : ℝ}
  {v : Ω → Columns f (List κ)} {g g' F : Ω → List κ → ℝ}

/-- Adding an integrable signed remainder keeps the same auxiliary source
and allows further terms to be incorporated before fixing the final row. -/
def StateSources.add_remainder (h : StateSources m d N t ρ A G U₁ (W₁ - W₂) v g)
    (he : ∀ z α, g' z α = g z α + F z α)
    (hi : Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z)) m)
    (hb : (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z) ∂m) ≤ W₂) :
    StateSources m d N t ρ A G U₁ W₁ v g' where
  u := h.u
  rest z := h.rest z + Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z)
  point z := by
    have hs : Orders.weighted (lowWords κ N) (lowPower d t) ρ (g' z) =
        Orders.weighted (lowWords κ N) (lowPower d t) ρ (g z) +
        Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z) := by
      simp only [Orders.weighted, he z, mul_add, Finset.sum_add_distrib]
    rw [hs, ← add_assoc]
    exact add_le_add (h.point z) le_rfl
  iu := h.iu
  ir := h.ir.add hi
  source := h.source
  total := by
    rw [integral_add h.ir hi]
    exact (add_le_add h.total hb).trans_eq (sub_add_cancel _ _)

end
end Cusp.StripNorm
