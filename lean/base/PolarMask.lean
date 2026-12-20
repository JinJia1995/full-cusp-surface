import MultiplierError
import PolarPair

/-!
# The matrix error on the central strip and its complement

On the central strip the derivative of A₀M has no pure kernel square.
Off the strip the lower bound j₀ for J converts a full square to the
weighted energy. Only that second estimate uses division by j₀.
-/

namespace Cusp.LowTest.Point

open Coercive
noncomputable section

variable {K V : Type*} [TopologicalSpace K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : Family K V} {M H ν δ j₀ : ℝ}

/-- Cost of the two terms that require no central compression. -/
def exterior (M H ν δ j₀ : ℝ) :=
  (M * H + errorConstant M H * ν * δ) / j₀ + errorConstant M H * (1 + ν)

theorem exterior_nonneg (hM : 0 ≤ M) (hh : 1 ≤ H) (hν : 0 ≤ ν)
    (hδ : 0 ≤ δ) (hj₀ : 0 < j₀) : 0 ≤ exterior M H ν δ j₀ := by
  have hH := zero_le_one.trans hh
  have hm : 0 < max 1 M := zero_lt_one.trans_le (le_max_left _ _)
  unfold exterior errorConstant
  positivity

theorem cutoff_sum {χ : ℝ} (hχ : χ ^ 2 ≤ 1) (u v : ℝ) :
    χ ^ 2 * (u + v) ≤ |u| + |v| :=
  (mul_le_mul_of_nonneg_left (add_le_add (le_abs_self u) (le_abs_self v))
    (sq_nonneg χ)).trans (mul_le_of_le_one_left (add_nonneg (abs_nonneg u) (abs_nonneg v)) hχ)

/-- At θ = 1 the kernel length is bounded by the second column length.
The latter may also contain a transverse component y. -/
theorem central_pair (p : Point f) (h : p.ErrorBounds M H δ) (hh : 1 ≤ H)
    (h0 : p.j.Ba (f.R p.j.k) (f.R p.j.k) = 0) (hM : 0 ≤ M)
    (hc : p.θ = 1) (z : V) (y : ℝ) :
    |p.j.Ba z z| ≤ 2 * M * H *
      (p.x2 z + Real.sqrt (p.x2 z) * Real.sqrt (p.y2 z y)) := by
  simp only [x2, y2, hc, one_mul]
  have hH := zero_le_one.trans hh
  refine (p.Ba_pair h0 h.Ba hh h.ambient z).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y)))
      (Real.sqrt_nonneg _))) (by positivity)

set_option maxHeartbeats 600000 in
/-- The only term involving the entire central square has coefficient
Cνδ. The other central terms are the orthogonal square and a mixed
product, with a constant independent of both ν and δ. -/
theorem matrix_bound (p : Point f) (h : p.ErrorBounds M H δ) (hh : 1 ≤ H)
    (h0 : p.j.Ba (f.R p.j.k) (f.R p.j.k) = 0)
    (hν : 0 ≤ ν) (hδ : 0 ≤ δ) (hsmall : 2 * ν * δ ≤ 1)
    (hM : 0 ≤ M) (hχ : p.χ ^ 2 ≤ 1) (hj₀ : 0 < j₀)
    (he : p.θ = 1 ∨ (p.θ = 0 ∧ j₀ ≤ p.j.J p.j.t p.j.a)) (z : V) (y : ℝ) :
    p.χ ^ 2 * (p.j.Ba z z + p.j.error ν z z) ≤
      errorConstant M H * ν * δ * (p.x2 z + p.y2 z y) +
      2 * M * H * (p.x2 z + Real.sqrt (p.x2 z) * Real.sqrt (p.y2 z y)) +
      exterior M H ν δ j₀ * (p.j.J p.j.t p.j.a * (f.sq p.j.k z + y ^ 2)) := by
  let P := errorConstant M H * ν * δ
  let Q := errorConstant M H * (1 + ν)
  let R := (M * H + P) / j₀
  let J := p.j.J p.j.t p.j.a
  let T := f.sq p.j.k z + y ^ 2
  have hH := zero_le_one.trans hh
  have hJ : 0 ≤ J := h.J
  have hP : 0 ≤ P := mul_nonneg (mul_nonneg h.constant_nonneg hν) hδ
  have hQ : 0 ≤ Q := mul_nonneg h.constant_nonneg (add_nonneg zero_le_one hν)
  have hR : 0 ≤ R := div_nonneg (add_nonneg (mul_nonneg hM hH) hP) hj₀.le
  have hz : f.sq p.j.k z ≤ T := le_add_of_nonneg_right (sq_nonneg y)
  have hT := (f.sq_nonneg p.j.k z).trans hz
  have herr : |p.j.error ν z z| ≤ (P + Q * J) * T :=
    (p.error_bound h hν hδ hsmall z).trans
      (mul_le_mul_of_nonneg_left hz (add_nonneg hP (mul_nonneg hQ hJ)))
  refine (cutoff_sum hχ _ _).trans ((add_le_add (le_refl _) herr).trans ?_)
  change _ ≤ P * (p.x2 z + p.y2 z y) +
    2 * M * H * (p.x2 z + Real.sqrt (p.x2 z) * Real.sqrt (p.y2 z y)) + (R + Q) * (J * T)
  rcases he with hc | ⟨_, hd⟩
  · have hlen : p.x2 z + p.y2 z y = T := by rw [p.lengths, hc, one_mul]
    rw [hlen]
    linarith only [p.central_pair h hh h0 hM hc z y, mul_nonneg hR (mul_nonneg hJ hT)]
  · have hb := metric_pair p.j.k h.Ba hh h.ambient z z
    rw [Real.mul_self_sqrt (f.sq_nonneg _ _)] at hb
    have hb' := hb.trans (mul_le_mul_of_nonneg_left hz (mul_nonneg hM hH))
    have hr : (M * H + P) * T ≤ R * (J * T) := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hT
      calc
        M * H + P = R * j₀ := (div_mul_cancel₀ _ hj₀.ne').symm
        _ ≤ R * J := mul_le_mul_of_nonneg_left hd hR
    have hx := p.x2_nonneg z
    have hy := p.y2_nonneg z y
    refine le_trans (b := (R + Q) * (J * T)) ?_ (le_add_of_nonneg_left (by positivity))
    linarith only [hb', hr]

end
end Cusp.LowTest.Point
