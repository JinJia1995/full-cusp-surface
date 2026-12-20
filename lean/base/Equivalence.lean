import Corrected
import Inverse

/-!
# The two pointwise equivalences in Section 5

The energy uses squared norms, summed over all transverse indices.
We keep this convention for both comparisons. The single coefficient
bound K can be chosen on an entire neighborhood. At top order it must
bound ‖J V‖², which only needs an upper bound on the positive spacing.
-/

namespace Cusp.Equivalence

open Cusp.Column Cusp.Corrected

noncomputable section

/-- A comparison of nonnegative quantities with a specified constant. -/
structure Compare (K x y : ℝ) : Prop where
  one : 1 ≤ K
  forward : x ≤ K * y
  reverse : y ≤ K * x

namespace Compare

variable {K L x y z : ℝ}

theorem trans (h : Compare K x y) (g : Compare L y z) : Compare (K * L) x z := by
  have hK := zero_le_one.trans h.one
  have hL := zero_le_one.trans g.one
  refine ⟨one_le_mul_of_one_le_of_one_le h.one g.one, ?_, ?_⟩
  · rw [mul_assoc]
    exact h.forward.trans (mul_le_mul_of_nonneg_left g.forward hK)
  · rw [mul_comm K, mul_assoc]
    exact g.reverse.trans (mul_le_mul_of_nonneg_left h.reverse hL)

theorem add (h : Compare K x y) (hz : 0 ≤ z) : Compare K (x + z) (y + z) := by
  have h₁ : z ≤ K * z := le_mul_of_one_le_left hz h.one
  refine ⟨h.one, ?_, ?_⟩
  · rw [mul_add]
    exact add_le_add h.forward h₁
  · rw [mul_add]
    exact add_le_add h.reverse h₁

theorem add_left (h : Compare K x y) (hz : 0 ≤ z) : Compare K (z + x) (z + y) := by
  rw [add_comm z x, add_comm z y]
  exact h.add hz

theorem sum {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (hK : 1 ≤ K) (h : ∀ i, Compare K (f i) (g i)) :
    Compare K (∑ i, f i) (∑ i, g i) := by
  refine ⟨hK, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).forward
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).reverse

end Compare

variable {ι E : Type*} [NormedAddCommGroup E] {K : ℝ}

/-- Adding or removing a vector whose squared norm costs at most K s. -/
theorem shear {s : ℝ} (hK : 1 ≤ K) (x y : E) (hy : ‖y‖ ^ 2 ≤ K * s) :
    Compare (2 * K + 1) (‖x + y‖ ^ 2 + s) (‖x‖ ^ 2 + s) := by
  have haux (r t : ℝ) (hr : 0 ≤ r) (ht : r ≤ t + ‖y‖) :
      r ^ 2 + s ≤ (2 * K + 1) * (t ^ 2 + s) := by
    have hs := pow_le_pow_left₀ hr ht 2
    have hk := le_mul_of_one_le_left (sq_nonneg t) hK
    linarith only [hs, hk, sq_nonneg t, sq_nonneg (t - ‖y‖), hy]
  refine ⟨by linarith only [hK], haux _ _ (norm_nonneg _) (norm_add_le _ _), ?_⟩
  apply haux _ _ (norm_nonneg _)
  simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y

variable [NormedSpace ℝ E]

theorem op_sq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : E →L[ℝ] F} (ha : ‖A‖ ^ 2 ≤ K) (v : E) : ‖A v‖ ^ 2 ≤ K * ‖v‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (A.le_opNorm v) 2
  rw [mul_pow] at h
  exact h.trans (mul_le_mul_of_nonneg_right ha (sq_nonneg _))

theorem smul_sq {p : E} (hp : ‖p‖ ^ 2 ≤ K) (r : ℝ) :
    ‖r • p‖ ^ 2 ≤ K * ‖r‖ ^ 2 := by
  rw [norm_smul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

variable [Fintype ι]

/-- The squared array norm. -/
def sq {F : Type*} [NormedAddCommGroup F] (u : ι → F) : ℝ := ∑ i, ‖u i‖ ^ 2

theorem sq_nonnegative {F : Type*} [NormedAddCommGroup F] (u : ι → F) : 0 ≤ sq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The scalar recovered from the corrected column is kᵢ/J. -/
def ratio (c : Coeff ι E) (u : Data ι E) (i : ι) : ℝ := u.k i / c.J

/-- These bounds concern the coefficients and the inverse constant a alone.
In particular neither the data nor a lower spacing cutoff enters K. -/
structure Bounds (c : Coeff ι E) (a K : ℝ) : Prop where
  one : 1 ≤ K
  normal : ‖c.M‖ ^ 2 ≤ K
  transverse : (∑ i, ‖c.C i‖ ^ 2) ≤ K
  recover : (‖c.P‖ / a) ^ 2 ≤ K
  projection : ‖c.P‖ ^ 2 ≤ K
  label : ‖c.ℓ‖ ^ 2 ≤ K
  polar : ‖c.R‖ ^ 2 ≤ K
  slope : ‖c.V‖ ^ 2 ≤ K
  scaled : ‖c.J • c.V‖ ^ 2 ≤ K

variable {c : Coeff ι E} {a : ℝ} {u : Data ι E}

/-- The inverse estimate in the form supplied by the graph-inverse lemma. -/
def Lower (c : Coeff ι E) (a : ℝ) : Prop :=
  ∀ v : E, c.ℓ v = 0 → a * ‖v‖ ≤ ‖c.P (c.M v)‖

omit [Fintype ι] in
theorem lower_of_normal [FiniteDimensional ℝ E] {b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (h : Inverse.Normal c.ℓ.toLinearMap c.R c.M.toLinearMap b) :
    ∃ a : ℝ, 0 < a ∧ Lower c a := by
  obtain ⟨a, ha, hl⟩ := h.lower
  exact ⟨a, ha, fun v hv => hl ⟨v, hv⟩⟩

namespace Bounds

variable (h : Bounds c a K)
include h

theorem normal_sq (ha : 0 < a) (hl : Lower c a) (hv : c.ℓ u.v = 0) :
    Compare K (‖c.M u.v‖ ^ 2) (‖u.v‖ ^ 2) := by
  have hv' : ‖u.v‖ ≤ ‖c.P‖ / a * ‖c.M u.v‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha, mul_comm]
    exact (hl u.v hv).trans (c.P.le_opNorm _)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hv' 2
  rw [mul_pow] at hs
  exact ⟨h.one, op_sq h.normal _, hs.trans (mul_le_mul_of_nonneg_right h.recover (sq_nonneg _))⟩

/-- Cauchy–Schwarz accounts for the entire transverse sum in Z. -/
theorem transverse_sq (u : Data ι E) :
    ‖∑ i, c.C i (c.Y u i)‖ ^ 2 ≤ K * sq (c.Y u) := by
  have ht : ‖∑ i, c.C i (c.Y u i)‖ ≤ ∑ i, ‖c.C i‖ * ‖c.Y u i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (c.C i).le_opNorm _)
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖c.C i‖)
      (fun i => ‖c.Y u i‖)).trans (mul_le_mul_of_nonneg_right h.transverse (sq_nonnegative _)))

theorem state (ha : 0 < a) (hl : Lower c a) (hv : c.ℓ u.v = 0) :
    Compare ((2 * K + 1) * K) (‖c.Z u‖ ^ 2 + sq (c.Y u)) (‖u.v‖ ^ 2 + sq (c.Y u)) :=
  (shear h.one (c.M u.v) _ (h.transverse_sq u)).trans
    ((h.normal_sq ha hl hv).add (sq_nonnegative _))

/-- The same comparison handles k and k/J by changing p from V to JV. -/
theorem slope_sq (u : Data ι E) (r : ι → ℝ) (p : E) (hp : ‖p‖ ^ 2 ≤ K)
    (hr : ∀ i, u.k i • c.V = r i • p) :
    Compare (2 * K + 1) (sq (c.Y u) + sq r) (sq u.w + sq r) := by
  unfold sq
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Compare.sum (by linarith only [h.one])
  intro i
  rw [Coeff.Y, hr, sub_eq_add_neg]
  exact shear h.one _ _ (by rw [norm_neg]; exact smul_sq hp (r i))

theorem corrected_sq (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hw : ∀ i, c.ℓ (u.w i) = 0) :
    Compare (2 * K + 1) (sq (B c u)) (sq (c.Y u) + sq (ratio c u)) := by
  unfold sq
  rw [← Finset.sum_add_distrib]
  apply Compare.sum (by linarith only [h.one])
  intro i
  have hr : ratio c u i = -c.ℓ (B c u i) := recover_ratio c u i hR hV (hw i)
  have hp : c.P (B c u i) = c.Y u i := by
    change B c u i - c.ℓ (B c u i) • c.R = _
    rw [show c.ℓ (B c u i) = -(ratio c u i) by rw [hr, neg_neg], neg_smul]
    unfold B ratio
    abel
  have ht : ‖-(ratio c u i • c.R)‖ ^ 2 ≤ K * ‖ratio c u i‖ ^ 2 := by
    rw [norm_neg]
    exact smul_sq h.polar _
  have hs := shear h.one (c.Y u i) _ ht
  refine ⟨hs.one, ?_, ?_⟩
  · change ‖c.Y u i - ratio c u i • c.R‖ ^ 2 ≤ _
    rw [sub_eq_add_neg]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hs.forward
  · have hy := op_sq h.projection (B c u i)
    rw [hp] at hy
    have hq : ‖ratio c u i‖ ^ 2 ≤ K * ‖B c u i‖ ^ 2 := by
      rw [hr, norm_neg]
      exact op_sq h.label _
    linarith only [hy, hq, sq_nonneg ‖B c u i‖]

end Bounds

/-- The comparison with one extra scalar array. It is either k or k/J. -/
theorem intermediate (h : Bounds c a K) (ha : 0 < a) (hl : Lower c a) (hv : c.ℓ u.v = 0)
    (r : ι → ℝ) (p : E) (hp : ‖p‖ ^ 2 ≤ K) (hr : ∀ i, u.k i • c.V = r i • p) :
    Compare ((2 * K + 1) * K * (2 * K + 1))
      (‖c.Z u‖ ^ 2 + sq (c.Y u) + sq r) (‖u.v‖ ^ 2 + sq u.w + sq r) := by
  have hz := (h.state ha hl hv).add (sq_nonnegative r)
  have hy := (h.slope_sq u r p hp hr).add_left (sq_nonneg ‖u.v‖)
  rw [← add_assoc, ← add_assoc] at hy
  exact hz.trans hy

/-- Section 5, lower orders. This comparison remains valid when J vanishes. -/
theorem equivlow (h : Bounds c a K) (ha : 0 < a) (hl : Lower c a) (hv : c.ℓ u.v = 0) :
    Compare ((2 * K + 1) * K * (2 * K + 1))
      (‖c.Z u‖ ^ 2 + sq (c.Y u) + sq u.k) (‖u.v‖ ^ 2 + sq u.w + sq u.k) :=
  intermediate h ha hl hv u.k c.V h.slope (fun _ => rfl)

theorem sq_ratio (c : Coeff ι E) (u : Data ι E) :
    sq (ratio c u) = sq u.k / c.J ^ 2 := by
  simp only [sq, ratio, norm_div, div_pow, Real.norm_eq_abs, sq_abs]
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Section 5, top order. Both inequalities use the same constant, which
contains no reciprocal of J. The quotient occurs only in the measured data. -/
theorem equivtop (h : Bounds c a K) (ha : 0 < a) (hl : Lower c a)
    (hJ : 0 < c.J) (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hv : c.ℓ u.v = 0) (hw : ∀ i, c.ℓ (u.w i) = 0) :
    Compare ((2 * K + 1) * ((2 * K + 1) * K * (2 * K + 1)))
      (‖c.Z u‖ ^ 2 + sq (B c u)) (‖u.v‖ ^ 2 + sq u.w + sq u.k / c.J ^ 2) := by
  have hc := (h.corrected_sq hR hV hw).add_left (sq_nonneg ‖c.Z u‖)
  rw [← add_assoc] at hc
  rw [← sq_ratio]
  refine hc.trans (intermediate h ha hl hv (ratio c u) (c.J • c.V) h.scaled ?_)
  intro i
  rw [ratio, smul_smul, div_mul_cancel₀ _ hJ.ne']

/-- An explicit choice of K. Replacing the individual entries by uniform
upper bounds gives one constant on a fixed family of states. -/
def majorant (c : Coeff ι E) (a jmax : ℝ) :=
  max 1 (max (‖c.M‖ ^ 2) (max (∑ i, ‖c.C i‖ ^ 2) (max ((‖c.P‖ / a) ^ 2)
    (max (‖c.P‖ ^ 2) (max (‖c.ℓ‖ ^ 2) (max (‖c.R‖ ^ 2)
      (max (‖c.V‖ ^ 2) (jmax ^ 2 * ‖c.V‖ ^ 2))))))))

theorem majorant_bounds {jmax : ℝ} (hJ : 0 ≤ c.J) (hmax : c.J ≤ jmax) :
    Bounds c a (majorant c a jmax) := by
  have hs : ‖c.J • c.V‖ ^ 2 ≤ jmax ^ 2 * ‖c.V‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hJ hmax 2) (sq_nonneg _)
  constructor
  all_goals unfold majorant
  · exact le_max_left _ _
  · iterate 1 apply le_max_of_le_right
    exact le_max_left _ _
  · iterate 2 apply le_max_of_le_right
    exact le_max_left _ _
  · iterate 3 apply le_max_of_le_right
    exact le_max_left _ _
  · iterate 4 apply le_max_of_le_right
    exact le_max_left _ _
  · iterate 5 apply le_max_of_le_right
    exact le_max_left _ _
  · iterate 6 apply le_max_of_le_right
    exact le_max_left _ _
  · iterate 7 apply le_max_of_le_right
    exact le_max_left _ _
  · iterate 8 apply le_max_of_le_right
    exact hs

end

end Cusp.Equivalence
