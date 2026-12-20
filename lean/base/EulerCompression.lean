import EulerPulse

/-!
# Compression of the acoustic speed

The unique peak of the cutoff profile fixes the point of first
compression. Its germ at the origin determines the cubic coefficient,
independently of how the profile is cut off away from the origin.
-/
namespace Cusp.Euler

open Filter
open scoped Topology

theorem pulse_cubic (v₀ A : ℝ) :
    deriv (deriv (deriv (pulse v₀ A))) 0 = 2*A := by
  have germ : deriv (pulse v₀ A) =ᶠ[𝓝 0] fun x => -A / (1+x^2) := by
    rw [pulse_deriv]
    filter_upwards [bump_near] with x hx
    rw [hx, ← mul_div_assoc, mul_one]
  have second : deriv (fun x : ℝ => -A / (1+x^2)) =
      fun x => 2*A*x / (1+x^2)^2 := by
    funext x
    have denom := ((hasDerivAt_id' x).pow 2).const_add 1
    rw [((hasDerivAt_const x (-A)).div denom (by dsimp; positivity)).deriv]
    ring
  rw [germ.deriv.deriv_eq, second]
  have axis := hasDerivAt_id' (0 : ℝ)
  have denom := ((axis.pow 2).const_add 1).pow 2
  rw [((axis.const_mul (2*A)).div denom (by norm_num)).deriv]
  norm_num

theorem pulse_compression (v₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    Plane.Compression (pulse v₀ A) 0 := by
  obtain ⟨d₁, s₁⟩ := contDiff_infty_iff_deriv.mp (pulse_smooth v₀ A)
  obtain ⟨d₂, s₂⟩ := contDiff_infty_iff_deriv.mp s₁
  have d₃ := (contDiff_infty_iff_deriv.mp s₂).1
  refine ⟨d₁, d₂, d₃ 0, ?_, ?_, ?_⟩
  · simp only [pulse_deriv, bump_peak, mul_one]
    exact neg_lt_zero.mpr hA
  · intro x hx
    simp only [pulse_deriv, bump_peak]
    exact mul_lt_mul_of_neg_left (bump_strict x hx) (neg_lt_zero.mpr hA)
  · rw [pulse_cubic]
    exact mul_pos zero_lt_two hA

theorem pulse_time (v₀ : ℝ) {A : ℝ} (hA : 0 < A) :
    Plane.T (pulse v₀ A) 0 = 1/A := by
  simp only [Plane.T, pulse_deriv, bump_peak, mul_one]
  field_simp

end Cusp.Euler
