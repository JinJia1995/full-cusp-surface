import PlaneDatum

/-!
# A backward time interval from the speed profile

At negative times the positive part of the speed derivative can reduce
the spacing. A compact bound on this derivative gives a common backward
time for all initial positions.
-/
namespace Cusp.SimpleWave
open Set Normal

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

theorem Datum.backward_time (wave : Datum b A f w x₀)
    (tail : ∃ r : ℝ, ∀ x, r ≤ |x| → deriv w x = 0) :
    ∃ α : ℝ, 0 < α ∧ ∀ q, α * deriv w q ≤ 1 := by
  obtain ⟨r,flat⟩ := tail
  obtain ⟨B,bound⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    (wave.speed.continuous_deriv (by simp)).continuousOn
  have pos : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨(max 1 B)⁻¹,inv_pos.mpr pos,?_⟩
  intro q
  rw [inv_mul_eq_div,div_le_one pos]
  rcases le_or_gt r |q| with far | near
  · rw [flat q far]
    exact pos.le
  · have h := bound q (abs_le.mp near.le)
    rw [Real.norm_eq_abs] at h
    exact ((le_abs_self _).trans h).trans (le_max_right _ _)

end Cusp.SimpleWave
