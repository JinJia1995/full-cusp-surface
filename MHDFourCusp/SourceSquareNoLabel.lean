import RowSquares
import MHDFourCusp.ValueAmplitudeIdentity

/-! The two source squares use no norm of the left functional.
Keeping their coefficient bounds separate avoids charging the inverse
amplitude of the label row to the fine and rough square tests. -/
set_option autoImplicit false
noncomputable section
namespace Cusp.TopTest.Jet
open Column Coupling Equivalence
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (j : Jet ι E) {M H : ℝ}

structure SourceBounds (c : Coeff ι E) (M : ℝ) : Prop where
  one : 1 ≤ M
  normal : ‖c.M‖ ^ 2 ≤ M
  transverse : (∑ i, ‖c.C i‖ ^ 2) ≤ M
  polar : ‖c.R‖ ^ 2 ≤ M
  slope : ‖c.V‖ ^ 2 ≤ M

omit j in
theorem SourceBounds.amplitude {b : Normal.Symbols ι E} [DecidableEq ι]
    {z : Frame.Q ι E} {a K : ℝ}
    (h : Equivalence.Bounds (b.coeff z) a M) (hK : 0 ≤ K) (hK' : K ≤ 1) :
    SourceBounds ((ValueRate.amplitudeSymbols b K).coeff z) M := by
  refine ⟨h.one,h.normal,h.transverse,?_,h.slope⟩
  change ‖K • b.R (Normal.Symbols.uk z)‖^2 ≤ M
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hK,mul_pow]
  have hp : K^2 ≤ 1 := by nlinarith [mul_nonneg hK (sub_nonneg.mpr hK')]
  exact (mul_le_of_le_one_left (sq_nonneg _) hp).trans h.polar

theorem row_transverse_source (hg : SourceBounds j.c M) (w : ι → E) :
    ‖∑ i, j.c.C i (w i)‖ ^ 2 ≤ M * Equivalence.sq w := by
  have ht : ‖∑ i, j.c.C i (w i)‖ ≤ ∑ i, ‖j.c.C i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (j.c.C i).le_opNorm _)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖j.c.C i‖)
      (fun i => ‖w i‖)).trans (mul_le_mul_of_nonneg_right hg.transverse (sq_nonnegative _)))

theorem imageB_square_source (hg : SourceBounds j.c M) :
    Equivalence.sq (imageB j.c j.F) ≤
      2 * M * (Equivalence.sq j.F.compat + Equivalence.sq j.F.k) := by
  unfold Equivalence.sq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    row_sub_sq (op_sq hg.normal (j.F.compat i)) (smul_sq hg.polar (j.F.k i))

theorem ehat_square_source (hg : SourceBounds j.c M) :
    Equivalence.sq (j.c.ehat j.e) ≤ 2 * M * j.roughRows := by
  unfold roughRows Equivalence.sq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    row_sub_sq (le_mul_of_one_le_left (sq_nonneg ‖j.e.w i‖) hg.one) (smul_sq hg.slope (j.e.k i))

theorem image_square_source (hg : SourceBounds j.c M) :
    ‖imageZ j.c j.F‖ ^ 2 + Equivalence.sq (imageB j.c j.F) ≤
      (1 + M) * (2 * M) * j.fineRows := by
  have hm := zero_le_one.trans hg.one
  have hz : ‖imageZ j.c j.F‖ ^ 2 ≤
      M * (2 * (‖j.F.v‖ ^ 2 + M * Equivalence.sq j.F.compat)) := by
    refine (op_sq hg.normal _).trans (mul_le_mul_of_nonneg_left ?_ hm)
    exact (row_add_sq _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (j.row_transverse_source hg j.F.compat)) (by norm_num))
  refine (add_le_add hz (j.imageB_square_source hg)).trans ?_
  unfold fineRows
  linarith only [mul_nonneg (sq_nonneg M) (sq_nonneg ‖j.F.v‖),
    mul_nonneg (sq_nonneg M) (sq_nonnegative j.F.k)]

theorem fine_square_source (hg : SourceBounds j.c M)
    (hs : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2)) :
    j.fineSquare ≤ fineCost ι M H * j.fineRows :=
  j.row_metric hg.one hs (j.image_square_source hg)

theorem rough_square_source (hg : SourceBounds j.c M)
    (hs : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2)) :
    j.roughSquare ≤ roughCost ι M H * j.roughRows := by
  refine j.row_metric hg.one hs (z := ∑ i, j.c.C i (j.c.ehat j.e i))
    (w := j.c.ehat j.e) (X := j.roughRows) ?_
  refine (add_le_add (j.row_transverse_source hg (j.c.ehat j.e)) le_rfl).trans ?_
  rw [add_comm (M * _), ← one_add_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (j.ehat_square_source hg)
    (add_nonneg zero_le_one (zero_le_one.trans hg.one))


end Cusp.TopTest.Jet
end

#print axioms Cusp.TopTest.Jet.fine_square_source
#print axioms Cusp.TopTest.Jet.rough_square_source
#print axioms Cusp.TopTest.Jet.SourceBounds.amplitude
