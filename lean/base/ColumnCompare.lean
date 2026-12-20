import StripNorm

/-!
# Comparing the column squares with the strip density

The scalar and geometric squares are common to the two densities. At
lower orders they control the extra term J |k|² in the column comparison.
At top order multiplication of the ratio square by J gives exactly the
inverse spacing term of the strip norm.
-/

namespace Cusp.Equivalence.Compare

variable {x y r K L : ℝ}

theorem scale (h : Compare L x y) (hr : 0 ≤ r) : Compare L (r * x) (r * y) := by
  refine ⟨h.one, ?_, ?_⟩
  · rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left h.forward hr
  · rw [mul_left_comm L]
    exact mul_le_mul_of_nonneg_left h.reverse hr

/-- Remove a common nonnegative summand already controlled by either
of the remaining expressions. -/
theorem drop_common (h : Compare L (x + r) (y + r))
    (hr : 0 ≤ r) (hx : r ≤ x) (hy : r ≤ y) (hK : 2 ≤ K) :
    Compare (K * L) x y := by
  have aux (a b : ℝ) (hb : r ≤ b) (ha : a + r ≤ L * (b + r)) : a ≤ K * L * b := by
    rw [mul_comm K L, mul_assoc]
    have hs : b + r ≤ K * b := calc
      _ ≤ b + b := add_le_add le_rfl hb
      _ = 2 * b := (two_mul b).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hK (hr.trans hb)
    exact (le_add_of_nonneg_right hr).trans
      (ha.trans (mul_le_mul_of_nonneg_left hs (zero_le_one.trans h.one)))
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_two.trans hK) h.one,
    aux _ _ hy h.forward, aux _ _ hx h.reverse⟩

end Cusp.Equivalence.Compare

namespace Cusp.StripNorm

open Frame Equivalence
noncomputable section

variable {ι E : Type*}

def column (w : Q ι E) : Column.Data ι E :=
  ⟨w.2.1.1, w.2.1.2, w.2.2.1, w.2.2.2⟩

/-- The top order comparison constant also pays for removing J |k|²
at every lower order. -/
def columnCost (K : ℝ) := (2 * K + 1) * ((2 * K + 1) * K * (2 * K + 1))

theorem columnCost_one {K : ℝ} (hK : 1 ≤ K) : 1 ≤ columnCost K := by
  have h : 1 ≤ 2 * K + 1 := by linarith only [hK]
  exact one_le_mul_of_one_le_of_one_le h
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h hK) h)

variable [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def columnDensity (N n : ℕ) (c : Column.Coeff ι E) (w : Q ι E) (p : ℝ) : ℝ :=
  base w p + c.J * (‖c.Z (column w)‖ ^ 2 +
    if n = N then Equivalence.sq (Corrected.B c (column w)) else Equivalence.sq (c.Y (column w)))

theorem columnDensity_nonneg (N n : ℕ) (c : Column.Coeff ι E) (w : Q ι E) (p : ℝ)
    (hj : 0 ≤ c.J) : 0 ≤ columnDensity N n c w p := by
  unfold columnDensity
  refine add_nonneg (base_nonneg _ _) (mul_nonneg hj (add_nonneg (sq_nonneg _) ?_))
  split <;> exact sq_nonnegative _

/-- Below top order only the commuted label constraint on v is needed. -/
theorem column_compare_low {N n : ℕ} (hn : n ≠ N) (w : Q ι E) (p : ℝ)
    {c : Column.Coeff ι E} {a K : ℝ} (h : Bounds c a K) (ha : 0 < a)
    (hl : Lower c a) (hJ : 0 ≤ c.J) (hi : c.J ≤ 1) (hv : c.ℓ w.2.2.1 = 0) :
    Compare (columnCost K) (columnDensity N n c w p) (density N n c.J w p) := by
  have hlow := ((equivlow (u := column w) h ha hl hv).scale hJ).add_left (base_nonneg w p)
  have hk : c.J * Equivalence.sq (column w).k ≤ base w p := by
    refine (mul_le_of_le_one_left (sq_nonnegative _) hi).trans ?_
    exact le_add_of_nonneg_left
      (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
  rw [mul_add c.J _ (Equivalence.sq (column w).k), mul_add c.J _ (Equivalence.sq (column w).k),
    ← add_assoc (base w p), ← add_assoc (base w p)] at hlow
  rw [columnDensity, density, if_neg hn, if_neg hn, add_zero]
  exact hlow.drop_common (mul_nonneg hJ (sq_nonnegative _))
    (hk.trans (le_add_of_nonneg_right
      (mul_nonneg hJ (add_nonneg (sq_nonneg _) (sq_nonnegative _)))))
    (hk.trans (le_add_of_nonneg_right (mul_nonneg hJ (state_nonneg w))))
    (by linarith only [h.one])

/-- One constant for all words. There is no reciprocal of J in that
constant, including at the top order. -/
theorem column_compare (N n : ℕ) (w : Q ι E) (p : ℝ) {c : Column.Coeff ι E} {a K : ℝ}
    (h : Bounds c a K) (ha : 0 < a) (hl : Lower c a) (hJ : 0 < c.J) (hi : c.J ≤ 1)
    (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hv : c.ℓ w.2.2.1 = 0) (hw : ∀ i, c.ℓ (w.2.2.2 i) = 0) :
    Compare (columnCost K) (columnDensity N n c w p) (density N n c.J w p) := by
  by_cases hn : n = N
  · have ht := ((equivtop (u := column w) h ha hl hJ hR hV hv hw).scale hJ.le).add_left
      (base_nonneg w p)
    have hq (r : ℝ) : c.J * (r / c.J ^ 2) = r / c.J := by
      rw [pow_two, ← div_div, mul_div_cancel₀ _ hJ.ne']
    rw [mul_add c.J _ (Equivalence.sq (column w).k / c.J ^ 2), hq, ← add_assoc (base w p)] at ht
    rw [columnDensity, density, if_pos hn, if_pos hn]
    exact ht
  · exact column_compare_low hn w p h ha hl hJ.le hi hv

end
end Cusp.StripNorm
