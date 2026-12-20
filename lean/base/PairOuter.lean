import PairCore
import LowerNorm

/-!
# The normal pairing outside the central region

The raw compatibility errors and the variation of the normal column
bound Q without transverse derivatives of the increment. On the exterior
the spacing is at least j, so a factor of J can be inserted at cost 1/j.
-/

namespace Cusp.StripNorm
open Frame Column LocalEnergy LocalOperator
noncomputable section

def outerQCost (ι : Type*) [Fintype ι] (L : ℝ) : ℝ :=
  1 + (Fintype.card ι : ℝ) * L + rowCost ι L

def outerCost (ι : Type*) [Fintype ι] (L j : ℝ) : ℝ :=
  (2 * L * (rowCost ι L + 1/2 * (L * rowCost ι L)) * (L * outerQCost ι L)) / j

theorem outerCost_nonneg (ι : Type*) [Fintype ι] {L j : ℝ} (hL : 1 ≤ L) (hj : 0 < j) :
    0 ≤ outerCost ι L j := by
  have h₀ := zero_le_one.trans hL
  have hd := rowCost_nonneg ι hL
  unfold outerCost outerQCost
  positivity

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Coeff ι E} {A B : Form E} {δ : Dir ι → Change ι E} {L : ℝ}

theorem LowerBounds.outer_Q (h : LowerBounds c A B δ L) (w : Q ι E) (r : Errors ι E) :
    ‖c.Q r (column w) δ‖ ≤ outerQCost ι L * (‖w‖ + Real.sqrt (rawSquare r)) := by
  let R := ‖w‖ + Real.sqrt (rawSquare r)
  have hr : Real.sqrt (rawSquare r) ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have hv : ‖r.v‖ ≤ 1 * R := by
    rw [one_mul]
    exact (Real.le_sqrt_of_sq_le (rawSquare_v r)).trans hr
  have hc (i : ι) : ‖r.compat i‖ ≤ 1 * R := by
    rw [one_mul]
    exact (norm_le_pi_norm r.compat i).trans
      ((Real.le_sqrt_of_sq_le ((array_sq r.compat).trans (rawSquare_compat r))).trans hr)
  have ht := (h.rows w (fun _ => 0) r).2.2.2.2
  have hw : ‖w‖ ≤ R := le_add_of_nonneg_right (Real.sqrt_nonneg _)
  have hu := ht.trans (mul_le_mul_of_nonneg_left hw (rowCost_nonneg ι h.one))
  simpa only [mul_one, Coeff.Q, outerQCost, R] using
    add_bound (add_bound hv (sum_bound fun i => map_bound (h.shift i) (hc i))) hu

theorem LowerBounds.mq_outer (h : LowerBounds c A B δ L) {η χ j : ℝ}
    (hη : |η| ≤ 1/2) (hχ : χ^2 ≤ 1) (hj : 0 < j) (hJ : j ≤ c.J)
    (w : Q ι E) (r : Errors ι E) :
    χ ^ 2 * lowerMQ c A η (column w) r δ ≤
      c.J * (outerCost ι L j * ‖w‖ * (‖w‖ + Real.sqrt (rawSquare r))) := by
  have hz := (h.rows w (fun _ => 0) r).1
  have hx := sub_bound hz (smul_bound hη (map_bound h.normal hz))
  have hy := map_bound h.normal (h.outer_Q w r)
  let x := c.Z (column w) - η • c.M (c.Z (column w))
  let y := c.M (c.Q r (column w) δ)
  have hL := zero_le_one.trans h.one
  have hf := (A.le_opNorm₂ x y).trans
    (mul_le_mul (mul_le_mul h.metric hx (norm_nonneg _) hL) hy (norm_nonneg _)
      (mul_nonneg hL ((norm_nonneg _).trans hx)))
  rw [Real.norm_eq_abs] at hf
  have hk := outerCost_nonneg ι h.one hj
  calc
    χ^2 * lowerMQ c A η (column w) r δ ≤ |lowerMQ c A η (column w) r δ| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
        (mul_le_of_le_one_left (abs_nonneg _) hχ)
    _ ≤ j * (outerCost ι L j * ‖w‖ * (‖w‖ + Real.sqrt (rawSquare r))) := by
      rw [lowerMQ, abs_mul, abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2)]
      refine (mul_le_mul_of_nonneg_left hf zero_le_two).trans_eq ?_
      rw [← mul_assoc j, ← mul_assoc j, outerCost, mul_div_cancel₀ _ hj.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hJ (by positivity)

end
end Cusp.StripNorm
