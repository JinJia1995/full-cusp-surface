import EulerPulse
import EulerWave
import LabelProfile

/-!
# A uniform lower bound for the sound variable

Starting from zero, the primitive of the bump meets at most two units
of its support in either direction. The bump is bounded by one, so the
speed changes by at most twice the amplitude. On each acoustic branch
we divide this bound by 1+κ to control the change of the sound variable.
-/
namespace Cusp.Euler

variable {n : ℕ} {κ s : ℝ}

theorem bump_primitive_bound (x : ℝ) : |∫ y in (0 : ℝ)..x, bump y| ≤ 2 := by
  refine StripNorm.profile_primitive_bound zero_le_two bump_smooth.continuous ?_ bump_vanish x
  intro y
  have pos := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg y)
  rw [bump,abs_of_nonneg (div_nonneg cutoff.nonneg pos.le),div_le_iff₀ pos,one_mul]
  exact cutoff.le_one.trans (le_add_of_nonneg_right (sq_nonneg _))

theorem pulse_lower (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
    {A : ℝ} (hA : 0 < A) (x : ℝ) :
    U none - 2*A/(1+κ) ≤ profile κ s U (pulse (speed κ s (U,0)) A) x none := by
  have sign : |s| = 1 := by rw [← Real.sqrt_sq_eq_abs,hs,Real.sqrt_one]
  rw [profile,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,pol_none,pulse,
    sub_sub_cancel,mul_neg,← sub_eq_add_neg,div_mul_eq_mul_div]
  apply sub_le_sub_left
  apply div_le_div_of_nonneg_right _ (add_pos zero_lt_one hk).le
  refine (le_abs_self _).trans ?_
  rw [abs_mul,sign,mul_one,abs_mul,abs_of_pos hA,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (bump_primitive_bound x) hA.le

theorem pulse_positive (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
    {A : ℝ} (hA : 0 < A) (small : 2*A < (1+κ)*U none) (x : ℝ) :
    0 < profile κ s U (pulse (speed κ s (U,0)) A) x none :=
  (sub_pos.mpr ((div_lt_iff₀' (add_pos zero_lt_one hk)).mpr small)).trans_le
    (pulse_lower hk hs U hA x)

end Cusp.Euler
