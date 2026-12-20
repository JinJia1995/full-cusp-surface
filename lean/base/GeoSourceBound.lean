import GeoFlux
import LocalState
import UniformTest
import RawSquare

/-!
# Testing all five raw errors in the geometric equations

The spacing source contains the normal state error, the scalar spacing
error and a sum of slope errors against the polarization derivatives.
The transverse source contains the W, K and compatibility errors. We
bound their two squares before applying Young's inequality in the
symmetrizing form. This leaves coefficient one on the geometric density.
-/

namespace Cusp.StripNorm
open Column Geometric Equivalence Frame LocalEnergy
noncomputable section

/-- The transverse sums are already included in the coefficient bounds. -/
def geoSourceCost (_ι : Type*) (M H : ℝ) : ℝ := |H| * (18 * |M|)

theorem geoSourceCost_nonneg (ι : Type*) (M H : ℝ) : 0 ≤ geoSourceCost ι M H := by
  unfold geoSourceCost
  positivity

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Coeff ι E} {A : Form E} {δ M H μ : ℝ}

def geoSourceA (c : Coeff ι E) (g : Errors ι E) : E :=
  c.J • g.v - g.j • c.R + c.J • (∑ i, g.k i • c.Ri i)

def geoSourceI (c : Coeff ι E) (g : Errors ι E) (i : ι) : E :=
  c.J • g.w i - g.k i • (c.R + c.J • c.V) + c.M (g.compat i)

theorem geo_source_a_sq (g : Errors ι E) (hc : Bounds c δ M)
    (hr : (∑ i, ‖c.Ri i‖ ^ 2) ≤ M) (hj : 0 ≤ c.J) (hi : c.J ≤ 1) :
    ‖geoSourceA c g‖ ^ 2 ≤ 4 * M * (‖g.v‖ ^ 2 + g.j ^ 2) + 2 * M * Equivalence.sq g.k := by
  have hv := (spacing_smul_sq hj hi g.v).trans
    (mul_le_mul_of_nonneg_right (hi.trans hc.one) (sq_nonneg _))
  have hR := smul_sq hc.polar g.j
  rw [Real.norm_eq_abs, sq_abs] at hR
  have hk := (spacing_smul_sq hj hi (∑ i, g.k i • c.Ri i)).trans
    ((mul_le_of_le_one_left (sq_nonneg _) hi).trans (slope_sum_sq g.toData hr))
  unfold geoSourceA
  refine (add_sq_bound _ _).trans ?_
  linarith only [sub_sq_bound (c.J • g.v) (g.j • c.R), hv, hR, hk]

/-- The first two terms are the geometric slope column of the raw
errors. Only the normal matrix on the compatibility error remains. -/
theorem geo_source_i_sq (g : Errors ι E) (hc : Bounds c δ M) (hj : 0 ≤ c.J) (hi : c.J ≤ 1) :
    Equivalence.sq (geoSourceI c g) ≤
      4 * M * (Equivalence.sq g.w + 4 * Equivalence.sq g.k) + 2 * M * Equivalence.sq g.compat := by
  have he : Equivalence.sq (geoSourceI c g) ≤
      2 * (Equivalence.sq (Gᵢ c g.toData) + M * Equivalence.sq g.compat) := by
    unfold Equivalence.sq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [slope_form]
    exact (add_sq_bound _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (op_sq hc.normal _)) zero_le_two)
  have hw := mul_le_mul_of_nonneg_right (hi.trans hc.one) (sq_nonnegative g.w)
  linarith only [he, hw, slope_columns_sq g.toData hc hj hi]

theorem geo_source_square (g : Errors ι E) (hc : Bounds c δ M)
    (hr : (∑ i, ‖c.Ri i‖ ^ 2) ≤ M) (hA : ∀ v, Compare H (A v v) (‖v‖ ^ 2))
    (hj : 0 ≤ c.J) (hi : c.J ≤ 1) :
    Coupling.square A (geoSourceA c g) (geoSourceI c g) ≤ geoSourceCost ι M H * rawSquare g := by
  have hm := zero_le_one.trans hc.one
  have hh := zero_le_one.trans (hA 0).one
  rw [geoSourceCost, abs_of_nonneg hh, abs_of_nonneg hm, mul_assoc H]
  refine (LocalState.metric hA _ _).forward.trans (mul_le_mul_of_nonneg_left ?_ hh)
  unfold rawSquare
  linarith only [geo_source_a_sq g hc hr hj hi, geo_source_i_sq g hc hj hi,
    mul_nonneg hm (sq_nonneg ‖g.v‖), mul_nonneg hm (sq_nonneg g.j),
    mul_nonneg hm (sq_nonnegative g.w), mul_nonneg hm (sq_nonnegative g.compat)]

/-- Use one Young coefficient for the spacing column and every slope. -/
theorem geo_source_young (c : Coeff ι E) (u : Data ι E) (g : Errors ι E)
    (hs : ∀ v w, A v w = A w v) (hp : ∀ v, 0 ≤ A v v) {p : ℝ} (h : 0 < p) :
    |GeoFlux.source c A u g| ≤ p * testedPair A (Gₐ c u) (Gₐ c u) (Gᵢ c u) +
      p⁻¹ * Coupling.square A (geoSourceA c g) (geoSourceI c g) := by
  have ha := Coupling.form_young A hs hp (Gₐ c u) (geoSourceA c g) h
  have hi := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => Coupling.form_young A hs hp (Gᵢ c u i) (geoSourceI c g i) h)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hi
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at hi
  change |2 * A (Gₐ c u) (geoSourceA c g) + ∑ i, 2 * A (Gᵢ c u i) (geoSourceI c g i)| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add ha ((Finset.abs_sum_le_sum_abs _ _).trans hi)).trans_eq ?_)
  unfold testedPair Coupling.square
  ring

theorem geo_source_bound (u : Q ι E) (g : Errors ι E) (hc : Bounds c δ M)
    (hr : (∑ i, ‖c.Ri i‖ ^ 2) ≤ M) (hA : ∀ v, Compare H (A v v) (‖v‖ ^ 2))
    (hs : ∀ v w, A v w = A w v) (hj : 0 ≤ c.J) (hi : c.J ≤ 1) (hm : 0 < μ) :
    |GeoFlux.source c A (column u) g| ≤
      μ ^ (-(4 : ℝ)/5) * testedPair A (Gₐ c (column u)) (Gₐ c (column u)) (Gᵢ c (column u)) +
        μ ^ ((4 : ℝ)/5) * geoSourceCost ι M H * rawSquare g := by
  have he : (μ ^ (-(4 : ℝ)/5))⁻¹ = μ ^ ((4 : ℝ)/5) := by
    rw [neg_div, Real.rpow_neg hm.le, inv_inv]
  refine (geo_source_young c (column u) g hs (form_nonneg hA)
    (Real.rpow_pos_of_pos hm (-(4 : ℝ)/5))).trans (add_le_add le_rfl ?_)
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (geo_source_square g hc hr hA hj hi)
    (Real.rpow_pos_of_pos hm _).le

variable [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → Form E}
  {K : Set (Q ι E)} {z : Q ι E}

theorem UniformTest.geo_source_bound (h : UniformTest b S K M H)
    (u : Q ι E) (g : Errors ι E) (hz : z ∈ K)
    (hj : 0 ≤ (b.coeff z).J) (hi : (b.coeff z).J ≤ 1) (hm : 0 < μ) :
    |GeoFlux.source (b.coeff z) (S z) (column u) g| ≤
      μ ^ (-(4 : ℝ)/5) * testedPair (S z) (Gₐ (b.coeff z) (column u))
        (Gₐ (b.coeff z) (column u)) (Gᵢ (b.coeff z) (column u)) +
        μ ^ ((4 : ℝ)/5) * geoSourceCost ι M H * rawSquare g := by
  obtain ⟨δ, _, hc⟩ := h.estimates
  exact StripNorm.geo_source_bound u g (hc z hz hj hi).1 (h.slopes z hz)
    (h.form z hz) (h.symm z hz) hj hi hm

end
end Cusp.StripNorm
