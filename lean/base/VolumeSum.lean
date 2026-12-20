import FluxBudget

/-!
# Summing the lower order volume terms

At each order the energy multiplier is the square of the derivative
weight at the actual word length. The bound for the signed integral
therefore follows by adding the absolute integral estimates.
-/

namespace Cusp.StripNorm
open MeasureTheory Weights

variable {κ Ω : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {m : Measure Ω}

theorem low_sum_volume (d N : ℕ) (t : κ) {ρ F V : ℝ} (hρ : 0 < ρ)
    (f : List κ → Ω → ℝ)
    (h : ∀ α : List κ, α.length ≤ N → Integrable (f α) m ∧
      Exchange.weight ρ (s₀ d) t α ^ 2 * (∫ z, |f α z| ∂m) ≤
        V * ρ ^ (-(4 : ℝ)/5) * F ^ 2) :
    Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ
      (fun α => f α z)) m ∧
    (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (fun α => f α z) ∂m) ≤
      ((lowWords κ N).card : ℝ) * V * (ρ ^ (-(4 : ℝ)/5) * F ^ 2) := by
  have hi (α : List κ) (ha : α ∈ lowWords κ N) := (h α (mem_lowWords.mp ha).le).1
  refine ⟨Orders.int_combine m (lowWords κ N) (lowPower d t) ρ hi, ?_⟩
  change (∫ z, Orders.combine (lowWords κ N) (lowPower d t) ρ f z ∂m) ≤ _
  rw [Orders.integral_combine m _ _ _ hi, Orders.weighted]
  have hb (α : List κ) (ha : α ∈ lowWords κ N) :
      ρ ^ (2 * lowPower d t α) * (∫ z, f α z ∂m) ≤ V * ρ ^ (-(4 : ℝ)/5) * F ^ 2 := by
    have hw : ρ ^ (2 * lowPower d t α) = Exchange.weight ρ (s₀ d) t α ^ 2 :=
      top_power_weight d t hρ (α := α) rfl
    rw [hw]
    have he := integral_mono (hi α ha) (hi α ha).abs (fun z => le_abs_self (f α z))
    exact (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans (h α (mem_lowWords.mp ha).le).2
  refine (Finset.sum_le_sum hb).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

end Cusp.StripNorm
