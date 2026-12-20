import TopTest

/-!
# Testing the fine and rough sources at top order

The two source groups use the same column square. The fine source
carries no spacing, so its Young coefficient is μ^(1/5). The rough
source is multiplied by J before testing. We keep that factor with
the column and use only J ≤ 1 on the source square.
-/

namespace Cusp.TopTest.Jet
open Coupling
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  (j : Jet ι E)

def columnSquare := square j.A (j.c.Z j.u) (Corrected.B j.c j.u)

def fineSquare := square j.A (imageZ j.c j.F) (imageB j.c j.F)

/-- The common factor J is kept outside this square. -/
def roughSquare := square j.A (∑ i, j.c.C i (j.c.ehat j.e i)) (j.c.ehat j.e)

theorem square_nonneg (z : E) (f : ι → E) : 0 ≤ square j.A z f :=
  add_nonneg (j.pos _) (Finset.sum_nonneg fun _ _ => j.pos _)

theorem column_nonneg : 0 ≤ j.columnSquare := j.square_nonneg _ _

theorem fine_nonneg : 0 ≤ j.fineSquare := j.square_nonneg _ _

theorem rough_nonneg : 0 ≤ j.roughSquare := j.square_nonneg _ _

/-- Apply the same scalar coefficient to every component in the
symmetrizing form. Summation does not increase either coefficient. -/
theorem pair_young (z : E) (f : ι → E) {C : ℝ} (hC : 0 < C) :
    |test j.A j.c j.u z f| ≤ C * j.columnSquare + C⁻¹ * square j.A z f := by
  have hz := form_young j.A j.frame.symm j.pos (j.c.Z j.u) z hC
  have hi := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => form_young j.A j.frame.symm j.pos (Corrected.B j.c j.u i) (f i) hC)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hi
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hi
  refine (abs_add_le _ _).trans ((add_le_add hz
    ((Finset.abs_sum_le_sum_abs _ _).trans hi)).trans_eq ?_)
  unfold columnSquare square
  ring

theorem rough_factor :
    test j.A j.c j.u (roughZ j.c j.e) (roughB j.c j.e) =
      j.c.J * test j.A j.c j.u (∑ i, j.c.C i (j.c.ehat j.e i)) (j.c.ehat j.e) := by
  simp only [test, roughZ, roughB, map_smul, smul_eq_mul, mul_add, Finset.mul_sum,
    mul_left_comm (2 : ℝ) j.c.J]

variable {μ : ℝ}

theorem fine_pair (hm : 0 < μ) (hl : μ ≤ j.c.J) :
    |test j.A j.c j.u (imageZ j.c j.F) (imageB j.c j.F)| ≤
      μ ^ (-(4 : ℝ) / 5) * (j.c.J * j.columnSquare) +
        μ ^ (-(1 : ℝ) / 5) * j.fineSquare := by
  have hc : μ ^ ((1 : ℝ) / 5) ≤ μ ^ (-(4 : ℝ) / 5) * j.c.J := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hm _).le)
    rw [← Real.rpow_add_one hm.ne', show -(4 : ℝ) / 5 + 1 = 1 / 5 by norm_num]
  have hi : (μ ^ ((1 : ℝ) / 5))⁻¹ = μ ^ (-(1 : ℝ) / 5) := by
    rw [neg_div, Real.rpow_neg hm.le]
  rw [← mul_assoc, ← hi]
  exact (j.pair_young _ _ (Real.rpow_pos_of_pos hm ((1 : ℝ) / 5))).trans
    (add_le_add (mul_le_mul_of_nonneg_right hc j.column_nonneg) le_rfl)

theorem rough_pair (hm : 0 < μ) (hi : j.c.J ≤ 1) :
    |test j.A j.c j.u (roughZ j.c j.e) (roughB j.c j.e)| ≤
      μ ^ (-(4 : ℝ) / 5) * (j.c.J * j.columnSquare) +
        μ ^ ((4 : ℝ) / 5) * j.roughSquare := by
  rw [j.rough_factor, abs_mul, abs_of_pos j.positive]
  have hc : (μ ^ (-(4 : ℝ) / 5))⁻¹ = μ ^ ((4 : ℝ) / 5) := by
    rw [neg_div, Real.rpow_neg hm.le, inv_inv]
  refine (mul_le_mul_of_nonneg_left
    (j.pair_young _ _ (Real.rpow_pos_of_pos hm (-(4 : ℝ) / 5))) j.positive.le).trans ?_
  rw [mul_add, mul_left_comm j.c.J, hc]
  exact add_le_add le_rfl (mul_le_of_le_one_left
    (mul_nonneg (Real.rpow_pos_of_pos hm _).le j.rough_nonneg) hi)

/-- The time-count term remains signed and separate. The estimate
uses the original column density J times the full square. -/
theorem pair_bound (hm : 0 < μ) (hl : μ ≤ j.c.J) (hi : j.c.J ≤ 1) :
    j.remaining - mixed j.A j.c j.u j.p (j.dJ .t) ≤
      2 * μ ^ (-(4 : ℝ) / 5) * (j.c.J * j.columnSquare) +
        μ ^ (-(1 : ℝ) / 5) * j.fineSquare + μ ^ ((4 : ℝ) / 5) * j.roughSquare := by
  rw [remaining, add_assoc, add_sub_cancel_left]
  refine (add_le_add ((le_abs_self _).trans (j.fine_pair hm hl))
    ((le_abs_self _).trans (j.rough_pair hm hi))).trans_eq ?_
  ring

end
end Cusp.TopTest.Jet
