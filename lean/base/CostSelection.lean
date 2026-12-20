import OrderBalance

/-!
# Choosing the central parameters before the exterior constants

The coefficient in the central estimate depends on the Cauchy
parameter ζ. We insert that dependence into the choice of ν. A
subsequent restriction on δ ensures comparison with the unmodified
density. Neither of these choices uses the exterior spacing bound.
-/
namespace Cusp.StripNorm

theorem select_central {c₀ cM D₀ M H radius : ℝ} (h₀ : 0 < c₀)
    (hm : 0 < cM) (hD : 0 ≤ D₀) (hM : 0 ≤ M) (hH : 1 ≤ H)
    (hr : 0 < radius) (A₀ G : ℝ) :
    ∃ ζ ν δ : ℝ,
      Closure.Admissible c₀ cM D₀ (Real.sqrt M * H) (radius / 2)
        (Absorption.cost A₀ G ζ) ζ ν δ ∧
      δ < radius ∧ (2*ν*δ)^2 * M * H^2 ≤ 1/4 := by
  have hp := mul_nonneg (Real.sqrt_nonneg M) (zero_le_one.trans hH)
  obtain ⟨ζ,ν,δ,h⟩ := Closure.choose_parameters h₀ hm hD hp (half_pos hr)
    (Absorption.cost A₀ G)
  refine ⟨ζ,ν,δ,h,h.width.trans_lt (half_lt_self hr),?_⟩
  have hν := zero_le_one.trans h.nu_large
  have hδ := h.width_pos
  have hs := pow_le_pow_left₀ (mul_nonneg (by positivity) hp) h.multiplier 2
  rw [mul_pow, mul_pow (Real.sqrt M), Real.sq_sqrt hM, ← mul_assoc] at hs
  exact hs.trans_eq (by norm_num)

/-- With the integrable error constants now fixed, the same tolerance
works for all smaller nonnegative entrance sizes, including zero. -/
theorem entrance_tolerance {A B ζ R K c : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hζ : 0 < ζ) (hR : 0 < R) (hK : 0 ≤ K) (hc : 0 < c) :
    ∃ εmax : ℝ, 0 < εmax ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ εmax →
      ε^2 < 1 ∧ K * (Real.exp (10 * ((A+(B+ζ))*(K+1)) / c) * (K+1) * ε^2) ≤ R^2 := by
  let t := 5 * ((A+(B+ζ))*(K+1)) / c
  let C := Real.exp t * (K+1)
  have h₁ : 1 ≤ Real.exp t := Real.one_le_exp_iff.mpr (by unfold t; positivity)
  have h₂ : 1 ≤ K + 1 := le_add_of_nonneg_left hK
  have hC : 0 < C := zero_lt_one.trans_le (one_le_mul_of_one_le_of_one_le h₁ h₂)
  refine ⟨min (1/2) (R / C), lt_min (by norm_num) (div_pos hR hC),?_⟩
  intro ε hε he
  obtain ⟨hhalf,hscale⟩ := le_min_iff.mp he
  refine ⟨(pow_le_pow_left₀ hε hhalf 2).trans_lt (by norm_num),?_⟩
  have ht : 10 * ((A+(B+ζ))*(K+1)) / c = t + t := by unfold t; ring
  rw [ht,Real.exp_add]
  calc
    _ ≤ (K+1) * (Real.exp t * Real.exp t * (K+1) * ε^2) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = (ε * C)^2 := by unfold C; ring
    _ ≤ R^2 := pow_le_pow_left₀ (mul_nonneg hε hC.le) ((le_div_iff₀ hC).mp hscale) 2

end Cusp.StripNorm
