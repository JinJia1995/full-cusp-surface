import FiberWindow

/-!
# Locating a zero of the limiting spacing

The uniform error first puts a zero in the interval where the compression
rate is Lipschitz. Subtracting the error at the central label then gains
one factor of the distance to the center. The quadratic lower bound for
the terminal reference spacing supplies the other factor.
-/
namespace Cusp.SimpleWave
open Set Frame Normal

variable {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ} {K : Set (Q ι E)}

set_option maxHeartbeats 1200000 in
theorem Reference.locate {r L ξ T : ℝ} {F : ℝ → ℝ}
    (ref : Reference b f w x₀ K) (hr : 0 < r) (hL : 0 < L) (hx : 0 ≤ ξ)
    (tiny : ξ*(ref.c/20) < ref.lower * r^2)
    (time : |T - Plane.T w x₀| ≤ ξ/100)
    (lip : ∀ p, |p| ≤ r →
      |deriv (w ∘ ref.ξ) p - deriv (w ∘ ref.ξ) 0| ≤ L * |p|)
    (near : ∀ p ∈ Icc (-ref.r) ref.r,
      |F p - (deriv ref.ξ p + T * deriv (w ∘ ref.ξ) p)| ≤ ξ*(ref.c/100))
    (tilt : ∀ p ∈ Icc (-ref.r) ref.r,
      |(F p - (deriv ref.ξ p + T * deriv (w ∘ ref.ξ) p)) -
        (F 0 - (deriv ref.ξ 0 + T * deriv (w ∘ ref.ξ) 0))| ≤ ξ*(ref.c/100)*|p|)
    (hn : 0 ≤ F 0) {a : ℝ} (ha : a ∈ Icc (-ref.r) ref.r) (zero : F a = 0) :
    |a| < r ∧ |a| ≤ ((ref.c+L)/(100*ref.lower))*ξ := by
  have ha' : |a| < 2*ref.r :=
    (abs_le.mpr ha).trans_lt (by linarith only [ref.width])
  obtain ⟨lower,_⟩ := ref.quadratic a ha'
  obtain ⟨slow,fast⟩ := ref.band a ha'
  have speed : |deriv (w ∘ ref.ξ) a| ≤ (21/20)*ref.c := by
    rw [abs_le]
    constructor <;> linarith only [slow,fast,ref.positive]
  have shift : |(T - Plane.T w x₀) * deriv (w ∘ ref.ξ) a| ≤ (ξ/100)*((21/20)*ref.c) := by
    rw [abs_mul]
    exact mul_le_mul time speed (abs_nonneg _) (by positivity)
  have coarse : ref.lower * a^2 ≤ ξ*(ref.c/20) := by
    linarith only [lower,zero,(abs_le.mp (near a ha)).1,(abs_le.mp shift).1,
      mul_nonneg hx ref.positive.le]
  have small : |a| < r := by
    by_contra! h
    have hsq : r^2 ≤ a^2 := (pow_le_pow_left₀ hr.le h 2).trans_eq (sq_abs a)
    exact not_le_of_gt (coarse.trans_lt tiny) (mul_le_mul_of_nonneg_left hsq ref.low.le)
  refine ⟨small,?_⟩
  by_cases h : a = 0
  · rw [h,abs_zero]
    exact mul_nonneg (div_nonneg (add_nonneg ref.positive.le hL.le)
      (mul_nonneg (by norm_num) ref.low.le)) hx
  obtain ⟨_,center⟩ := ref.quadratic 0 (by rw [abs_zero]; exact mul_pos zero_lt_two ref.width)
  have drift : |(T - Plane.T w x₀) *
      (deriv (w ∘ ref.ξ) a - deriv (w ∘ ref.ξ) 0)| ≤ (ξ/100)*(L*|a|) := by
    rw [abs_mul]
    exact mul_le_mul time (lip a small.le) (abs_nonneg _) (by positivity)
  have fine : ref.lower * a^2 ≤ ξ*((ref.c+L)/100)*|a| := by
    linarith only [lower,center,zero,hn,(abs_le.mp (tilt a ha)).1,(abs_le.mp drift).1]
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (by norm_num : (0:ℝ) < 100) ref.low)]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr h)
  rw [← sq_abs] at fine
  linarith only [fine]

end Cusp.SimpleWave
