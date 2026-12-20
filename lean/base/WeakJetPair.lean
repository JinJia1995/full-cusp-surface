import CellWeak

/-!
# Subtracting the scalar tests for two weak limits

A square-integrable test can be paired with either limit by Hölder's
inequality. The projected difference multiplied by a bounded measurable
weight is again square integrable. Exchanging the two limits changes
the sign of this test, so the two vanishing pairings give the integral
of the weighted square.
-/
namespace Cusp.Reg
open Filter MeasureTheory

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_pair_difference (U V : Lp E 2 μ) (φ : E →L[ℝ] ℝ)
    {ψ : X → ℝ} (test : MemLp ψ 2 μ)
    (eq : (∫ x, ψ x * φ (U x) ∂μ) = ∫ x, ψ x * φ (V x) ∂μ) :
    (∫ x, ψ x * φ (U x - V x) ∂μ) = 0 := by
  have finite (W : Lp E 2 μ) : Integrable (fun x => ψ x * φ (W x)) μ :=
    test.integrable_mul (φ.comp_memLp' (Lp.memLp W))
  simp only [map_sub,mul_sub]
  rw [integral_sub (finite U) (finite V),eq,sub_self]

theorem zero_pair_square (U V : Lp E 2 μ) (φ : E →L[ℝ] ℝ)
    {χ : X → ℝ} (bounded : ∃ C : ℝ, ∀ x, ‖χ x‖ ≤ C) (meas : Measurable χ)
    (first : (∫ x, (χ x * φ (U x - V x)) * φ (U x) ∂μ) = 0)
    (second : (∫ x, (χ x * φ (V x - U x)) * φ (V x) ∂μ) = 0) :
    (∫ x, (χ x * φ (U x - V x)) * φ (U x - V x) ∂μ) = 0 := by
  obtain ⟨C,hC⟩ := bounded
  have weight : MemLp χ ⊤ μ :=
    memLp_top_of_bound meas.aestronglyMeasurable C (Eventually.of_forall hC)
  have diff : MemLp (fun x => φ (U x - V x)) 2 μ :=
    φ.comp_memLp' ((Lp.memLp U).sub (Lp.memLp V))
  have test : MemLp (fun x => χ x * φ (U x - V x)) 2 μ := diff.mul weight
  refine zero_pair_difference U V φ test ?_
  have swap (x : X) : χ x * φ (V x - U x) * φ (V x) =
      -(χ x * φ (U x - V x) * φ (V x)) := by
    rw [← neg_sub (U x) (V x),map_neg,mul_neg,neg_mul]
  simp only [swap,integral_neg,neg_eq_zero] at second
  exact first.trans second.symm

end Cusp.Reg
