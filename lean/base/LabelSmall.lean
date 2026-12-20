import CostRealization

/-!
# Smallness for the envelope and the entrance energy

Reserve a quarter of the radius for the integrated bound and a
quarter for the entrance maximum. The weight of the entrance
energy is paid once, with the initial lower bound for J.
-/
namespace Cusp.StripNorm

theorem label_small {P c ρ : ℝ} (hP : 0 ≤ P) (hc : 0 < c) (hr : 0 < ρ) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1/2 ∧ ∃ E : ℝ, 0 < E ∧ ∀ ε₀ : ℝ, ε₀ ≤ E →
      P * ε₀ + 2 * (P * R) / c ≤ ρ / 2 := by
  have h : 0 < P + 1 := by positivity
  let R := min (1/2) (ρ*c/8 / (P+1))
  have hR : 0 < R := lt_min (by norm_num) (by positivity)
  have hR₁ : R * (P+1) ≤ ρ*c/8 := (le_div_iff₀ h).mp (min_le_right _ _)
  have ht : 2 * (P * R) / c ≤ ρ / 4 := by
    apply (div_le_iff₀ hc).mpr
    linarith only [hR₁,hR]
  let E := ρ/4 / (P+1)
  have hE : 0 < E := by unfold E; positivity
  have hE₁ : E * (P+1) = ρ/4 := div_mul_cancel₀ _ h.ne'
  refine ⟨R,hR,min_le_left _ _,E,hE,?_⟩
  intro ε₀ he
  have hu := mul_le_mul_of_nonneg_left he hP
  linarith only [ht,hu,hE₁,hE]

theorem entrance_scale {j E : ℝ} (hj : 0 < j) (he : 0 < E) :
    ∃ E₀ : ℝ, 0 < E₀ ∧ ∀ ε₀ : ℝ, 0 ≤ ε₀ → ε₀ ≤ E₀ → (1+1/j) * ε₀^2 ≤ E^2 := by
  have h : 0 < 1 + 1/j := by positivity
  have hs := Real.sqrt_pos.mpr h
  refine ⟨E / Real.sqrt (1+1/j), div_pos he hs, ?_⟩
  intro ε₀ h₀ hε
  have hb := pow_le_pow_left₀ (mul_nonneg h₀ hs.le) ((le_div_iff₀ hs).mp hε) 2
  rwa [mul_pow, Real.sq_sqrt h.le, mul_comm] at hb

end Cusp.StripNorm
