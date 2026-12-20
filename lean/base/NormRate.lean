import ValuePair

/-!
# Differentiating a value square

The graph hypotheses supply differentiability of the squared norm.
The reverse triangle inequality bounds its differential without
choosing a scalar product on the state space.
-/
namespace Cusp.StripNorm
open Filter Set
open scoped Topology ContDiff
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem norm_square_change (v w : E) :
    ‖‖v‖^2 - ‖w‖^2‖ ≤ ‖v-w‖ * (‖v‖ + ‖w‖) := by
  rw [Real.norm_eq_abs, sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _)
    (norm_nonneg _)), mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le v w)
    (add_nonneg (norm_nonneg _) (norm_nonneg _))

theorem norm_square_rate {f : ℝ → E} {v : E} {a : ℝ}
    (hf : HasDerivAt f v 0) (hd : HasDerivAt (fun s => ‖f s‖^2) a 0) :
    |a| ≤ 2 * ‖f 0‖ * ‖v‖ := by
  have hc : Tendsto (fun t => f (0+t)) (𝓝[≠] (0:ℝ)) (𝓝 (f 0)) := by
    simpa only [zero_add] using hf.continuousAt.continuousWithinAt (s := {0}ᶜ)
  have hu := hf.tendsto_slope_zero.norm.mul (hc.norm.add_const ‖f 0‖)
  rw [show 2 * ‖f 0‖ * ‖v‖ = ‖v‖ * (‖f 0‖ + ‖f 0‖) by ring, ← Real.norm_eq_abs]
  apply le_of_tendsto_of_tendsto hd.tendsto_slope_zero.norm hu
  filter_upwards with t
  simp only [norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_square_change _ _) (norm_nonneg _)

theorem value_young {μ J v w : ℝ} (hm : 0 < μ) (hj : μ ≤ J) :
    2*v*w ≤ μ ^ (-(1:ℝ)/2) * (v^2 + J*w^2) := by
  rw [neg_div, Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow,
    le_inv_mul_iff₀ (Real.sqrt_pos.mpr hm)]
  calc
    _ ≤ v^2 + (Real.sqrt μ)^2*w^2 := by nlinarith only [sq_nonneg (v-Real.sqrt μ*w)]
    _ ≤ _ := by rw [Real.sq_sqrt hm.le]; exact add_le_add le_rfl
                   (mul_le_mul_of_nonneg_right hj (sq_nonneg _))

theorem norm_rate_weighted {f : ℝ → E} {v : E} {μ J a : ℝ}
    (hf : HasDerivAt f v 0) (hd : HasDerivAt (fun s => ‖f s‖^2) a 0)
    (hm : 0 < μ) (hj : μ ≤ J) :
    |a| ≤ μ ^ (-(1:ℝ)/2) * (‖f 0‖^2 + J*‖v‖^2) :=
  (norm_square_rate hf hd).trans (value_young hm hj)

end
end Cusp.StripNorm
