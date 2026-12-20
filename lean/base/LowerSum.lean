import LowSpatialSum

/-!
# Adding an upper bound for one part of the local sources

We only integrate the explicit, nonnegative upper bound for the
terms carrying J. The unweighted term keeps its own sign.
-/
namespace Cusp.StripNorm
open MeasureTheory Weights LowTest
noncomputable section

variable {κ Ω : Type*} [MeasurableSpace Ω] [Fintype κ] [DecidableEq κ] {m : Measure Ω}

theorem low_sum_j (d N : ℕ) (t : κ) {ρ F V : ℝ} (hρ : 0 < ρ)
    (f : List κ → Ω → ℝ)
    (h : ∀ α : List κ, α.length < N → Integrable (f α) m ∧
      Exchange.weight ρ (s₀ d) t α ^ 2 * (∫ z, f α z ∂m) ≤
        V * ρ ^ (-(9 : ℝ)/10) * F ^ 2) :
    Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ
      (fun α => f α z)) m ∧
    (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (fun α => f α z) ∂m) ≤
      ((lowWords κ N).card : ℝ) * V * (ρ ^ (-(9 : ℝ)/10) * F ^ 2) := by
  have hi (α : List κ) (ha : α ∈ lowWords κ N) := (h α (mem_lowWords.mp ha)).1
  refine ⟨Orders.int_combine m (lowWords κ N) (lowPower d t) ρ hi, ?_⟩
  change (∫ z, Orders.combine (lowWords κ N) (lowPower d t) ρ f z ∂m) ≤ _
  rw [Orders.integral_combine m _ _ _ hi, Orders.weighted]
  have hb (α : List κ) (ha : α ∈ lowWords κ N) :
      ρ ^ (2 * lowPower d t α) * (∫ z, f α z ∂m) ≤ V * ρ ^ (-(9 : ℝ)/10) * F ^ 2 := by
    have hw : ρ ^ (2 * lowPower d t α) = Exchange.weight ρ (s₀ d) t α ^ 2 :=
      top_power_weight d t hρ (α := α) rfl
    rw [hw]
    exact (h α (mem_lowWords.mp ha)).2
  refine (Finset.sum_le_sum hb).trans_eq ?_
  simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

variable {T E : Type*} [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Coercive.Family T E} {t : κ} {d N : ℕ} {ρ A G U₁ W₁ W₂ : ℝ}
  {v : Ω → Columns f (List κ)} {g g' F : Ω → List κ → ℝ}


def StateSources.add_major (h : StateSources m d N t ρ A G U₁ (W₁ - W₂) v g)
    (hρ : 0 ≤ ρ)
    (he : ∀ z α, α.length < N → g' z α ≤ g z α + F z α)
    (hi : Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z)) m)
    (hb : (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z) ∂m) ≤ W₂) :
    StateSources m d N t ρ A G U₁ W₁ v g' where
  u := h.u
  rest z := h.rest z + Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z)
  point z := by
    have hs : Orders.weighted (lowWords κ N) (lowPower d t) ρ (g' z) ≤
        Orders.weighted (lowWords κ N) (lowPower d t) ρ (g z) +
        Orders.weighted (lowWords κ N) (lowPower d t) ρ (F z) := by
      unfold Orders.weighted
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun α ha => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (he z α (mem_lowWords.mp ha)) (Real.rpow_nonneg hρ _)
    rw [← add_assoc]
    exact hs.trans (add_le_add (h.point z) le_rfl)
  iu := h.iu
  ir := h.ir.add hi
  source := h.source
  total := by
    rw [integral_add h.ir hi]
    exact (add_le_add h.total hb).trans_eq (sub_add_cancel _ _)

end
end Cusp.StripNorm
