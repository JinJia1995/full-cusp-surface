import LowerRows
import LowerNorm

/-!
# The lower order terms multiplied by the spacing

Keep one column at the current order in each product. The other factor can
be a column, a raw error or a transverse derivative. This separates the
two factors to which the spacing weights will be applied in the integral.
-/

namespace Cusp.StripNorm
open Frame Column LocalEnergy LocalOperator
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem lower_form_abs {F : Form E} {x y : E} {L X Y : ℝ}
    (hF : ‖F‖ ≤ L) (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ Y) :
    |F x y| ≤ L * X * Y := by
  have hf := (F.le_opNorm x).trans (mul_le_mul hF hx (norm_nonneg _)
    ((norm_nonneg F).trans hF))
  rw [← Real.norm_eq_abs]
  exact ((F x).le_opNorm y).trans (mul_le_mul hf hy (norm_nonneg _)
    ((norm_nonneg (F x)).trans hf))

theorem lower_sum_abs {ι : Type*} [Fintype ι] {g : ι → ℝ} {K : ℝ}
    (hg : ∀ i, |g i| ≤ K) : |∑ i, g i| ≤ (Fintype.card ι : ℝ) * K := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hg i)

variable {ι : Type*} [Fintype ι] {c : Coeff ι E} {A B : Form E}
  {δ : Dir ι → Change ι E} {L η : ℝ}

/-- The normal multiplier costs at most 1 + L/2. Each transverse
direction contributes one material term and one doubled source term. -/
theorem LowerBounds.product_of_rows (h : LowerBounds c A B δ L) (hη : |η| ≤ 1/2)
    {u : Data ι E} {du : ι → Data ι E} {r : Errors ι E} {D X R : ℝ}
    (hD : 0 ≤ D) (hX : X ≤ R)
    (hz : ‖c.Z u‖ ≤ D * X) (hy : ∀ i, ‖c.Y u i‖ ≤ D * X)
    (hrz : ‖rowZ c u du r δ‖ ≤ D * R) (hry : ∀ i, ‖rowY c u du r δ i‖ ≤ D * R) :
    |lowerJ c A B η u du r δ| ≤
      (2 * (1 + L/2) + 3 * (Fintype.card ι : ℝ)) * L * D ^ 2 * X * R := by
  have ht := sub_bound hz (smul_bound hη (map_bound h.normal hz))
  have h₁ := lower_form_abs h.metric ht hrz
  have h₂ := lower_sum_abs (fun i => lower_form_abs h.material (hy i)
    ((hy i).trans (mul_le_mul_of_nonneg_left hX hD)))
  have h₃ := lower_sum_abs (fun i => lower_form_abs h.metric (hy i) (hry i))
  unfold lowerJ
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ zero_le_two) h₂)
    (mul_le_mul_of_nonneg_left h₃ zero_le_two)).trans_eq (by ring)

def lowerProductCost (ι : Type*) [Fintype ι] (L : ℝ) : ℝ :=
  (2 * (1 + L/2) + 3 * (Fintype.card ι : ℝ)) * L * rowCost ι L ^ 2

theorem lowerProductCost_nonneg (ι : Type*) [Fintype ι] {L : ℝ} (h : 1 ≤ L) :
    0 ≤ lowerProductCost ι L := by
  have hL : 0 ≤ L := zero_le_one.trans h
  unfold lowerProductCost
  positivity

theorem LowerBounds.product (h : LowerBounds c A B δ L) {η : ℝ} (hη : |η| ≤ 1/2)
    (w : Q ι E) (v : ι → Q ι E) (r : Errors ι E) :
    |lowerJ c A B η (column w) (fun i => column (v i)) r δ| ≤
      lowerProductCost ι L * ‖w‖ *
        (‖w‖ + Real.sqrt (rawSquare r) + Real.sqrt (Equivalence.sq v)) := by
  obtain ⟨hz,hy,hrz,hry,_⟩ := h.rows w v r
  have hw : ‖w‖ ≤ ‖w‖ + Real.sqrt (rawSquare r) + Real.sqrt (Equivalence.sq v) :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  exact h.product_of_rows hη (rowCost_nonneg ι h.one) hw hz hy hrz hry

end
end Cusp.StripNorm
