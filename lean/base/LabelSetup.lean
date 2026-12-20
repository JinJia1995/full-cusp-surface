import LabelFunction

/-!
# Testing the equation with the primitive of the label cutoff

The indicator is bounded both by the cutoff square and by that
square times the normalized derivative. The derivative is nonnegative
also outside the central strip.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {π : D →L[ℝ] ℝ} {ν δ a₀ : ℝ} {lab : Ω → ℝ}

theorem LabelWeight.small (g : LabelWeight e t a π a₀ ν δ η)
    (hM : 0 ≤ M) (h : (2*ν*δ)^2 * M * H^2 ≤ 1/4) (x : D) :
    η x ^ 2 * M * H ^ 2 ≤ 1/4 := by
  have hl := pow_le_pow_left₀ (abs_nonneg _) (g.size x) 2
  rw [sq_abs] at hl
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hM)
    (sq_nonneg H)).trans h

omit [TopologicalSpace Ω] in
theorem LabelWeight.setup (g : LabelWeight e t a π a₀ ν δ η)
    (lift : ∀ z, MetricLift b S f (q (X τ z)))
    (label : ∀ z, π (X τ z) - a₀ = lab z)
    (cut : ∀ z, |lab z| ≤ δ → χ z = 1) :
    MultiplierSetup f {z | |lab z| ≤ δ} e t a q b S η χ (X τ) ν := by
  refine ⟨lift,fun _ => g.smooth.differentiable le_rfl _,
    fun _ => Filter.Eventually.of_forall (g.fixed _),?_,?_⟩
  · intro z
    by_cases hz : z ∈ {u | |lab u| ≤ δ}
    · rw [indicator_of_mem hz, cut z hz, one_pow]
    · rw [indicator_of_not_mem hz]
      exact sq_nonneg _
  · intro z
    by_cases hz : z ∈ {u | |lab u| ≤ δ}
    · have ha : |π (X τ z) - a₀| ≤ δ := by rw [label]; exact hz
      rw [indicator_of_mem hz, cut z hz, one_pow, g.unit _ ha, one_mul]
    · rw [indicator_of_not_mem hz]
      exact mul_nonneg (sq_nonneg _) (g.sign _)

end
end Cusp.StripNorm
