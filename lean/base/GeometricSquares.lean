import ColumnCompare
import Geometric

/-!
# Comparing the geometric columns with the strip variables

Applying the label to each geometric column recovers the corresponding
spacing or slope. In the other direction every state derivative enters
with a factor J. The remaining transverse sum is bounded by the squared
array norm of the derivatives of the polarization.
-/

namespace Cusp.StripNorm

open Frame Column Geometric Equivalence
noncomputable section

variable {ι E : Type*} [Fintype ι] {a K : ℝ}

def geo (w : Q ι E) := (column w).j ^ 2 + Equivalence.sq (column w).k

def geoCost (K : ℝ) := 12 * K

theorem geoCost_one (hK : 1 ≤ K) : 1 ≤ geoCost K := by
  unfold geoCost
  linarith only [hK]

theorem geo_nonneg (w : Q ι E) : 0 ≤ geo w :=
  add_nonneg (sq_nonneg _) (sq_nonnegative _)

variable [NormedAddCommGroup E]

theorem base_eq_geo (w : Q ι E) (p : ℝ) :
    base w p = (‖w.1‖ ^ 2 + p ^ 2) + geo w :=
  add_assoc _ _ _

theorem add_sq_bound (x y : E) : ‖x + y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2
  linarith only [h, sq_nonneg (‖x‖ - ‖y‖)]

theorem sub_sq_bound (x y : E) : ‖x - y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) := by
  simpa only [sub_eq_add_neg, norm_neg] using add_sq_bound x (-y)

variable [NormedSpace ℝ E] {c : Coeff ι E}

def gcols (c : Coeff ι E) (ξ : Data ι E) :=
  ‖Gₐ c ξ‖^2 + Equivalence.sq (Gᵢ c ξ)

theorem gcols_nonneg (c : Coeff ι E) (ξ : Data ι E) : 0 ≤ gcols c ξ :=
  add_nonneg (sq_nonneg _) (sq_nonnegative _)

/-- Recovery by the label requires no lower bound on spacing. -/
theorem geo_le_gcols (w : Q ι E) (h : Bounds c a K)
    (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hv : c.ℓ w.2.2.1 = 0) (hw : ∀ i, c.ℓ (w.2.2.2 i) = 0)
    (hRi : ∀ i, c.ℓ (c.Ri i) = 0) :
    geo w ≤ geoCost K * gcols c (column w) := by
  have hj := op_sq h.label (Gₐ c (column w))
  rw [recover_j c (column w) hR hRi hv, norm_neg, Real.norm_eq_abs, sq_abs] at hj
  have hk (i : ι) : ‖(column w).k i‖^2 ≤ K * ‖Gᵢ c (column w) i‖^2 := by
    have hi := op_sq h.label (Gᵢ c (column w) i)
    rwa [recover_k c (column w) i hR hV (hw i), norm_neg] at hi
  have hc : K ≤ geoCost K := by unfold geoCost; linarith only [h.one]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (gcols_nonneg c (column w)))
  rw [gcols, mul_add, Equivalence.sq, Finset.mul_sum]
  exact add_le_add hj (Finset.sum_le_sum fun i _ => hk i)

/-- Cauchy–Schwarz for the slope correction in Gₐ. -/
theorem slope_sum_sq (ξ : Data ι E) (hsum : (∑ i, ‖c.Ri i‖^2) ≤ K) :
    ‖∑ i, ξ.k i • c.Ri i‖^2 ≤ K * Equivalence.sq ξ.k := by
  have h : ‖∑ i, ξ.k i • c.Ri i‖ ≤ ∑ i, ‖c.Ri i‖ * ‖ξ.k i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c.Ri i‖)
      (fun i => ‖ξ.k i‖)).trans (mul_le_mul_of_nonneg_right hsum (sq_nonnegative _)))

theorem spacing_smul_sq {J : ℝ} (hJ : 0 ≤ J) (hi : J ≤ 1) (x : E) :
    ‖J • x‖^2 ≤ J * ‖x‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, pow_two J]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hJ hi) (sq_nonneg _)

theorem spacing_column_sq (ξ : Data ι E) (h : Bounds c a K) (hJ : 0 ≤ c.J)
    (hi : c.J ≤ 1) (hsum : (∑ i, ‖c.Ri i‖^2) ≤ K) :
    ‖Gₐ c ξ‖^2 ≤ 4 * (c.J * ‖ξ.v‖^2 + K * Equivalence.sq ξ.k) + 2 * K * ξ.j^2 := by
  have hx : ‖Xa c ξ‖^2 ≤ 2 * (c.J * ‖ξ.v‖^2 + K * Equivalence.sq ξ.k) :=
    (add_sq_bound _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (spacing_smul_sq hJ hi ξ.v) (slope_sum_sq ξ hsum)) zero_le_two)
  have hj := (spacing_smul_sq hJ hi (Xa c ξ)).trans
    ((mul_le_of_le_one_left (sq_nonneg _) hi).trans hx)
  have hr := smul_sq h.polar ξ.j
  rw [Real.norm_eq_abs, sq_abs] at hr
  unfold Gₐ Flux.geometric
  exact (sub_sq_bound _ _).trans (by linarith only [hj, hr])

theorem slope_columns_sq (ξ : Data ι E) (h : Bounds c a K) (hJ : 0 ≤ c.J)
    (hi : c.J ≤ 1) :
    Equivalence.sq (Gᵢ c ξ) ≤ 2 * (c.J * Equivalence.sq ξ.w + 4*K * Equivalence.sq ξ.k) := by
  have hf : ‖c.R + c.J • c.V‖^2 ≤ 4 * K :=
    (add_sq_bound _ _).trans (by linarith only [h.polar, h.scaled])
  unfold Equivalence.sq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [slope_form]
  exact (sub_sq_bound _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (spacing_smul_sq hJ hi _) (smul_sq hf _)) zero_le_two)

/-- The coefficient is independent of J and of the number of slope
directions once their squared array norm has been bounded. -/
theorem gcols_le (w : Q ι E) (h : Bounds c a K) (hJ : 0 ≤ c.J) (hi : c.J ≤ 1)
    (hsum : (∑ i, ‖c.Ri i‖^2) ≤ K) :
    gcols c (column w) ≤ geoCost K * (geo w + c.J * state w) := by
  let ξ := column w
  have hv := le_mul_of_one_le_left (mul_nonneg hJ (sq_nonneg ‖ξ.v‖)) h.one
  have hw := le_mul_of_one_le_left (mul_nonneg hJ (sq_nonnegative ξ.w)) h.one
  have hj := mul_nonneg (zero_le_one.trans h.one) (sq_nonneg ξ.j)
  change ‖Gₐ c ξ‖^2 + Equivalence.sq (Gᵢ c ξ) ≤
    12*K * (ξ.j^2 + Equivalence.sq ξ.k + c.J * (‖ξ.v‖^2 + Equivalence.sq ξ.w))
  linarith only [spacing_column_sq ξ h hJ hi hsum, slope_columns_sq ξ h hJ hi,
    hv, hw, hj, mul_nonneg hJ (sq_nonneg ‖ξ.v‖), mul_nonneg hJ (sq_nonnegative ξ.w)]

end
end Cusp.StripNorm
