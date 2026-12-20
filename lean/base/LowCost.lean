import DriftBound
import PolarMask

/-!
# Dependence of the lower order volume bound on the minimum spacing

Only the drift term containing a spatial derivative of J loses a
factor ρ⁻¹ᐟ². First keep this exponent, then compare it with the
common exponent −9/10 used in the energy inequality.
-/

namespace Cusp.StripNorm

noncomputable section

def volumeCost (ι : Type*) [Fintype ι] (M H ν δ j₀ ρ : ℝ) :=
  LowTest.Point.exterior M H ν δ j₀ + driftCost ι M ρ

variable (ι : Type*) [Fintype ι] {M H ν δ j₀ ρ : ℝ}

theorem volumeCost_nonneg (hm : 0 ≤ M) (hh : 1 ≤ H) (hν : 0 ≤ ν)
    (hδ : 0 ≤ δ) (hj : 0 < j₀) (hr : 0 < ρ) :
    0 ≤ volumeCost ι M H ν δ j₀ ρ :=
  add_nonneg (LowTest.Point.exterior_nonneg hm hh hν hδ hj) (driftCost_nonneg ι hm hr)

theorem volumeCost_half (hm : 0 ≤ M) (hh : 1 ≤ H) (hν : 0 ≤ ν)
    (hδ : 0 ≤ δ) (hj : 0 < j₀) (hr : 0 < ρ) (hi : ρ ≤ 1) :
    volumeCost ι M H ν δ j₀ ρ ≤ volumeCost ι M H ν δ j₀ 1 * ρ ^ (-(1 : ℝ) / 2) := by
  have hw : 1 ≤ ρ ^ (-(1 : ℝ) / 2) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hr hi
      (show -(1 : ℝ) / 2 ≤ 0 by norm_num)
  have hc : 0 ≤ LowTest.Point.exterior M H ν δ j₀ + (2 + (Fintype.card ι : ℝ)) * M :=
    add_nonneg (LowTest.Point.exterior_nonneg hm hh hν hδ hj) (by positivity)
  have hs : (Fintype.card ι : ℝ) * M ^ 2 / Real.sqrt ρ =
      (Fintype.card ι : ℝ) * M ^ 2 * ρ ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hr.le,
      ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  unfold volumeCost driftCost
  rw [hs, Real.sqrt_one, div_one]
  linarith only [le_mul_of_one_le_right hc hw]

theorem volumeCost_le (hm : 0 ≤ M) (hh : 1 ≤ H) (hν : 0 ≤ ν)
    (hδ : 0 ≤ δ) (hj : 0 < j₀) (hr : 0 < ρ) (hi : ρ ≤ 1) :
    volumeCost ι M H ν δ j₀ ρ ≤ volumeCost ι M H ν δ j₀ 1 * ρ ^ (-(9 : ℝ) / 10) :=
  (volumeCost_half ι hm hh hν hδ hj hr hi).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hr hi (by norm_num))
      (volumeCost_nonneg ι hm hh hν hδ hj zero_lt_one))

end
end Cusp.StripNorm
