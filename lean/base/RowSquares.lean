import JetPair
import LocalState

/-!
# From the row errors to the two source squares

The fine terms use the three remainders after the local splitting.
The rough terms use the W and K rows before the factor J is restored.
The sum of the squared transverse operator norms is already bounded by M,
so Cauchy–Schwarz handles the full sum without a further dimension factor.
-/
namespace Cusp.TopTest.Jet

open Column Coupling Equivalence
noncomputable section

def fineCost (_ι : Type*) (M H : ℝ) := |H| * ((1 + |M|) * (2 * |M|))

def roughCost (ι : Type*) (M H : ℝ) := fineCost ι M H

theorem fineCost_nonneg (ι : Type*) (M H : ℝ) : 0 ≤ fineCost ι M H := by
  unfold fineCost
  positivity

theorem roughCost_nonneg (ι : Type*) (M H : ℝ) : 0 ≤ roughCost ι M H :=
  fineCost_nonneg ι M H

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (j : Jet ι E) {a M H : ℝ}

def fineRows := ‖j.F.v‖ ^ 2 + Equivalence.sq j.F.compat + Equivalence.sq j.F.k

def roughRows := Equivalence.sq j.e.w + Equivalence.sq j.e.k

theorem fineRows_nonneg : 0 ≤ j.fineRows :=
  add_nonneg (add_nonneg (sq_nonneg _) (sq_nonnegative _)) (sq_nonnegative _)

theorem roughRows_nonneg : 0 ≤ j.roughRows :=
  add_nonneg (sq_nonnegative _) (sq_nonnegative _)

omit [Fintype ι] [NormedSpace ℝ E] in
theorem row_add_sq (v w : E) :
    ‖v + w‖ ^ 2 ≤ 2 * (‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le v w) 2).trans ?_
  linarith only [sq_nonneg (‖v‖ - ‖w‖)]

omit [Fintype ι] [NormedSpace ℝ E] in
theorem row_sub_sq {v w : E} {x y : ℝ}
    (hv : ‖v‖ ^ 2 ≤ M * x) (hw : ‖w‖ ^ 2 ≤ M * y) :
    ‖v - w‖ ^ 2 ≤ 2 * M * (x + y) := by
  rw [sub_eq_add_neg]
  refine (row_add_sq v (-w)).trans ?_
  rw [norm_neg, mul_assoc, mul_add M]
  exact mul_le_mul_of_nonneg_left (add_le_add hv hw) (by norm_num)

/-- Shifted transverse matrices acting on any array of errors. -/
theorem row_transverse (hg : Equivalence.Bounds j.c a M) (w : ι → E) :
    ‖∑ i, j.c.C i (w i)‖ ^ 2 ≤ M * Equivalence.sq w := by
  have ht : ‖∑ i, j.c.C i (w i)‖ ≤ ∑ i, ‖j.c.C i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (j.c.C i).le_opNorm _)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖j.c.C i‖)
      (fun i => ‖w i‖)).trans (mul_le_mul_of_nonneg_right hg.transverse (sq_nonnegative _)))

theorem imageB_square (hg : Equivalence.Bounds j.c a M) :
    Equivalence.sq (imageB j.c j.F) ≤
      2 * M * (Equivalence.sq j.F.compat + Equivalence.sq j.F.k) := by
  unfold Equivalence.sq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    row_sub_sq (op_sq hg.normal (j.F.compat i)) (smul_sq hg.polar (j.F.k i))

theorem ehat_square (hg : Equivalence.Bounds j.c a M) :
    Equivalence.sq (j.c.ehat j.e) ≤ 2 * M * j.roughRows := by
  unfold roughRows Equivalence.sq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    row_sub_sq (le_mul_of_one_le_left (sq_nonneg ‖j.e.w i‖) hg.one) (smul_sq hg.slope (j.e.k i))

theorem image_square (hg : Equivalence.Bounds j.c a M) :
    ‖imageZ j.c j.F‖ ^ 2 + Equivalence.sq (imageB j.c j.F) ≤
      (1 + M) * (2 * M) * j.fineRows := by
  have hm := zero_le_one.trans hg.one
  have hz : ‖imageZ j.c j.F‖ ^ 2 ≤
      M * (2 * (‖j.F.v‖ ^ 2 + M * Equivalence.sq j.F.compat)) := by
    refine (op_sq hg.normal _).trans (mul_le_mul_of_nonneg_left ?_ hm)
    exact (row_add_sq _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (j.row_transverse hg j.F.compat)) (by norm_num))
  refine (add_le_add hz (j.imageB_square hg)).trans ?_
  unfold fineRows
  linarith only [mul_nonneg (sq_nonneg M) (sq_nonneg ‖j.F.v‖),
    mul_nonneg (sq_nonneg M) (sq_nonnegative j.F.k)]

/-- Only one form comparison is needed after the Euclidean estimate. -/
theorem row_metric (hM : 1 ≤ M) (hs : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2))
    {z : E} {w : ι → E} {X : ℝ}
    (h : ‖z‖ ^ 2 + Equivalence.sq w ≤ (1 + M) * (2 * M) * X) :
    Coupling.square j.A z w ≤ fineCost ι M H * X := by
  have hH : 0 ≤ H := zero_le_one.trans (hs 0).one
  rw [fineCost, abs_of_nonneg hH, abs_of_nonneg (zero_le_one.trans hM), mul_assoc H]
  exact (LocalState.metric hs z w).forward.trans (mul_le_mul_of_nonneg_left h hH)

theorem fine_square (hg : Equivalence.Bounds j.c a M)
    (hs : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2)) :
    j.fineSquare ≤ fineCost ι M H * j.fineRows :=
  j.row_metric hg.one hs (j.image_square hg)

theorem rough_square (hg : Equivalence.Bounds j.c a M)
    (hs : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2)) :
    j.roughSquare ≤ roughCost ι M H * j.roughRows := by
  refine j.row_metric hg.one hs (z := ∑ i, j.c.C i (j.c.ehat j.e i))
    (w := j.c.ehat j.e) (X := j.roughRows) ?_
  refine (add_le_add (j.row_transverse hg (j.c.ehat j.e)) le_rfl).trans ?_
  rw [add_comm (M * _), ← one_add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (j.ehat_square hg)
    (add_nonneg zero_le_one (zero_le_one.trans hg.one))

end
end Cusp.TopTest.Jet
