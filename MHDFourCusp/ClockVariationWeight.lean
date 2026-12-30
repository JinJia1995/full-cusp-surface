import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing the plane pressure Hessian

On the entrance strip put H = ε(τ−s). The lower bound H ≥ 3ε⁵¹/4
implies ε²⁶|b| ≤ H + b². Hence ε²⁶ |∂ᵦJ| is bounded by a constant
times J. The first jet error has two terms. Only ε²⁸ needs this bound,
since the term Jε²⁷ already contains a factor of J.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation

variable {ε J m K L ρ σ H b Y Z : ℝ}

/-- K is an upper bound for J and m is the lower comparison constant. -/
def budget (σ m K L ρ : ℝ) :=
  1 + K + K^2 + |σ| * (2*L/m + L*(ρ+1))

theorem budget_pos (σ : ℝ) (hm : 0 < m) (hK : 0 < K) (hL : 0 < L) (hρ : 0 < ρ) :
    0 < budget σ m K L ρ := by unfold budget; positivity

theorem jet_bound (σ : ℝ) (he : 0 < ε) (hu : ε ≤ 1)
    (hm : 0 < m) (hL : 0 < L) (hρ : 0 < ρ) (hj : 0 < J) (hK : J ≤ K) :
    ε^28 + J * ε^27 ≤ budget σ m K L ρ * ε^2 ∧
    J^2 * ε^27 ≤ budget σ m K L ρ * ε^2 := by
  have hk := hj.trans_le hK
  have h₁ := pow_le_pow_of_le_one he.le hu (by decide : 2 ≤ 27)
  have h₂ := pow_le_pow_of_le_one he.le hu (by decide : 2 ≤ 28)
  have h₃ : 1 + K + K^2 ≤ budget σ m K L ρ := le_add_of_nonneg_right (by positivity)
  constructor
  · refine (add_le_add h₂ (mul_le_mul hK h₁ (pow_pos he _).le hk.le)).trans ?_
    have hh := (le_add_of_nonneg_right (sq_nonneg K)).trans h₃
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg ε)]
  have hh := (le_add_of_nonneg_left (show 0 ≤ 1 + K by positivity)).trans h₃
  exact mul_le_mul ((pow_le_pow_left₀ hj.le hK 2).trans hh) h₁
    (pow_pos he _).le ((sq_nonneg K).trans hh)

theorem weighted_slope (he : 0 < ε) (hu : ε ≤ 1) (hm : 0 < m) (hL : 0 < L)
    (hH : 3*ε^51/4 ≤ H) (hl : m*(H+b^2) ≤ J) (hy : |Y| ≤ L*(|b|+H)) :
    ε^26 * |Y| ≤ 2*L/m * J := by
  have hp : 0 < H := lt_of_lt_of_le (by positivity) hH
  have hs : ε^26 * |b| ≤ H + b^2 := by
    have hb := sq_nonneg (|b| - ε^26)
    rw [sub_sq,sq_abs] at hb
    linarith only [hb,sq_nonneg b,hH,pow_le_pow_of_le_one he.le hu (by decide : 51 ≤ 52),
      pow_pos he 51]
  have hh := mul_le_of_le_one_left hp.le (pow_le_one₀ he.le hu (n := 26))
  have hb : ε^26 * (|b|+H) ≤ 2*(H+b^2) := by linarith only [hs,hh,sq_nonneg b]
  calc
    _ ≤ L * (ε^26 * (|b|+H)) := by
      rw [mul_left_comm L]
      exact mul_le_mul_of_nonneg_left hy (pow_pos he _).le
    _ ≤ L * (2*(H+b^2)) := mul_le_mul_of_nonneg_left hb hL.le
    _ = 2*L/m * (m*(H+b^2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

theorem weighted_error (he : 0 < ε) (hu : ε ≤ 1) (hm : 0 < m) (hL : 0 < L)
    (hK : 0 < K) (hj : 0 < J) (hH : 3*ε^51/4 ≤ H) (hH' : H ≤ 1)
    (hl : m*(H+b^2) ≤ J) (hb : |b| ≤ ρ) (hy : |Y| ≤ L*(|b|+H))
    (hz : J * |Z| ≤ |σ| * |Y|) :
    (ε^28 + J * ε^27) * |Z| ≤ budget σ m K L ρ * ε^2 := by
  have h₁ : ε^26 * |Z| ≤ |σ| * (2*L/m) := by
    apply le_of_mul_le_mul_left _ hj
    calc
      _ = ε^26 * (J*|Z|) := by ring
      _ ≤ ε^26 * (|σ| * |Y|) := mul_le_mul_of_nonneg_left hz (pow_pos he _).le
      _ = |σ| * (ε^26 * |Y|) := by ring
      _ ≤ |σ| * (2*L/m * J) := mul_le_mul_of_nonneg_left
        (weighted_slope he hu hm hL hH hl hy) (abs_nonneg _)
      _ = _ := by ring
  have h₂ := hz.trans (mul_le_mul_of_nonneg_left
    (hy.trans (mul_le_mul_of_nonneg_left (add_le_add hb hH') hL.le)) (abs_nonneg _))
  calc
    _ = (ε^26 * |Z|) * ε^2 + (J * |Z|) * ε^27 := by ring
    _ ≤ |σ| * (2*L/m) * ε^2 + |σ| * (L*(ρ+1)) * ε^2 :=
      add_le_add (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _))
        (mul_le_mul h₂ (pow_le_pow_of_le_one he.le hu (by decide : 2 ≤ 27))
          (pow_pos he _).le ((mul_nonneg hj.le (abs_nonneg _)).trans h₂))
    _ ≤ _ := by
      unfold budget
      linarith only [mul_nonneg (show 0 ≤ 1 + K + K^2 by positivity) (sq_nonneg ε)]

end MHDFourCusp.Terminal.ClockVariation
end
