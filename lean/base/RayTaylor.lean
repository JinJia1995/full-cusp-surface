import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

/-!
# Taylor's estimate along a segment

The parameter on the segment is s = t². We keep each integral
remainder vector valued until the last step. This gives the weight
t^(2k+1) directly, without integrating a singular function at zero.
-/
namespace Cusp.Cell
open Set MeasureTheory
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (g : ℕ → ℝ → F) (hg : ∀ j t, HasDerivAt (g j) (g (j+1) t) t)

def rayTerm (j : ℕ) (t : ℝ) : F :=
  ((t^2)^j * (2*t)) • g (j+1) (t^2)

def rayMoment (j : ℕ) : F := ∫ t in (0:ℝ)..1, rayTerm g j t

include hg

theorem rayTerm_continuous (j : ℕ) : Continuous (rayTerm g j) := by
  have hc : Continuous (g (j+1)) := continuous_iff_continuousAt.mpr fun t =>
    (hg (j+1) t).continuousAt
  exact (((continuous_id.pow 2).pow j).mul (continuous_const.mul continuous_id)).smul
    (hc.comp (continuous_id.pow 2))

theorem rayTerm_deriv (j : ℕ) (t : ℝ) :
    HasDerivAt (fun u => (u ^ 2) ^ (j+1) • g (j+1) (u^2))
      (rayTerm g (j+1) t + ((j:ℝ)+1) • rayTerm g j t) t := by
  have h : HasDerivAt (fun u : ℝ => u ^ 2) (2*t) t := by
    simpa using (hasDerivAt_id' t).pow 2
  have hd := (h.pow (j+1)).smul ((hg (j+1) (t^2)).scomp t h)
  simpa only [Function.comp_apply, rayTerm, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel,
    smul_smul, mul_assoc] using hd

variable [CompleteSpace F]

theorem rayMoment_zero : rayMoment g 0 = g 0 1 - g 0 0 := by
  have hd (t : ℝ) : HasDerivAt (fun u => g 0 (u^2)) (rayTerm g 0 t) t := by
    have h : HasDerivAt (fun u : ℝ => u ^ 2) (2*t) t := by
      simpa using (hasDerivAt_id' t).pow 2
    simpa only [rayTerm,pow_zero,one_mul] using (hg 0 (t^2)).scomp t h
  simpa only [rayMoment,one_pow,zero_pow (by decide : 2 ≠ 0)] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((rayTerm_continuous g hg 0).intervalIntegrable 0 1)

/-- Integrating the derivative of s^(j+1) g_(j+1)(s) gives the
recursion before any norm estimate. -/
theorem rayMoment_step (j : ℕ) :
    rayMoment g (j+1) + ((j:ℝ)+1) • rayMoment g j = g (j+1) 1 := by
  have hi := (rayTerm_continuous g hg (j+1)).intervalIntegrable (μ := volume) 0 1
  have hj : IntervalIntegrable (fun t => ((j:ℝ)+1) • rayTerm g j t) volume 0 1 :=
    (continuous_const.smul (rayTerm_continuous g hg j)).intervalIntegrable 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => rayTerm_deriv g hg j t) (hi.add hj)
  rw [intervalIntegral.integral_add hi hj, intervalIntegral.integral_smul] at he
  simpa [rayMoment] using he

theorem rayMoment_bound (j : ℕ) :
    ‖rayMoment g j‖ ≤ ‖g (j+1) 1‖ + ‖rayMoment g (j+1)‖ := by
  have he := eq_sub_of_add_eq ((add_comm _ _).trans (rayMoment_step g hg j))
  have h1 : 1 ≤ (j:ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg j)
  calc
    _ ≤ ((j:ℝ)+1) * ‖rayMoment g j‖ := le_mul_of_one_le_left (norm_nonneg _) h1
    _ = ‖((j:ℝ)+1) • rayMoment g j‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans h1)]
    _ ≤ _ := by rw [he]; exact norm_sub_le _ _

theorem rayMoment_sum (k : ℕ) :
    ‖g 0 0‖ ≤ (∑ j ∈ Finset.range (k+1), ‖g j 1‖) + ‖rayMoment g k‖ := by
  induction k with
  | zero =>
    rw [Finset.sum_range_one, rayMoment_zero g hg, norm_sub_rev (g 0 1)]
    exact sub_le_iff_le_add'.mp (norm_sub_norm_le (g 0 0) (g 0 1))
  | succ k ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact ih.trans (add_le_add le_rfl (rayMoment_bound g hg k))

theorem ray_taylor {k : ℕ} :
    ‖g 0 0‖ ≤ (∑ j ∈ Finset.range (k+1), ‖g j 1‖) +
      ∫ t in (0:ℝ)..1, t ^ (2*k+1) * (2 * ‖g (k+1) (t^2)‖) := by
  refine (rayMoment_sum g hg k).trans (add_le_add le_rfl ?_)
  unfold rayMoment
  refine (intervalIntegral.norm_integral_le_integral_norm (f := rayTerm g k)
    (μ := volume) zero_le_one).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  change ‖((t^2)^k * (2*t)) • g (k+1) (t^2)‖ = t ^ (2*k+1) * (2 * ‖g (k+1) (t^2)‖)
  have hpos : 0 ≤ (t^2)^k * (2*t) :=
    mul_nonneg (pow_nonneg (sq_nonneg t) k) (mul_nonneg zero_le_two ht.1)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, pow_succ t (2*k), pow_mul t 2 k]
  ring

end
end Cusp.Cell
