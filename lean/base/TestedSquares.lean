import GeometricSquares
import ColumnIntegral
import LocalEnergy

/-!
# The tested density in Section 9

The value of the state and the position use the original norm. Every
column uses the symmetrizer A. Only below top order, and only in the
Z square, the second argument is changed by the multiplier I − r M,
where r = ν ω at the point under consideration.
-/

namespace Cusp.Equivalence.Compare

theorem add_pair {L x y z w : ℝ} (h : Compare L x y) (g : Compare L z w) :
    Compare L (x + z) (y + w) := by
  refine ⟨h.one, ?_, ?_⟩
  · rw [mul_add]
    exact add_le_add h.forward g.forward
  · rw [mul_add]
    exact add_le_add h.reverse g.reverse

end Cusp.Equivalence.Compare

namespace Cusp.StripNorm

open Column Geometric Frame LocalEnergy Equivalence
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a K L r : ℝ} {c : Coeff ι E} {A : Form E}

def transverseColumns (N n : ℕ) (c : Coeff ι E) (x : Data ι E) : ι → E :=
  if n = N then Corrected.B c x else c.Y x

def testVector (N n : ℕ) (c : Coeff ι E) (r : ℝ) (z : E) : E :=
  if n = N then z else z - r • c.M z

def euclideanDensity (N n : ℕ) (c : Coeff ι E) (w : Q ι E) (p : ℝ) : ℝ :=
  (‖w.1‖ ^ 2 + p ^ 2) + gcols c (column w) +
    c.J * (‖c.Z (column w)‖ ^ 2 + Equivalence.sq (transverseColumns N n c (column w)))

/-- The pair of columns is a single longitudinal column and its
transverse array. Only the first column has a separate test vector. -/
def testedPair (A : Form E) (v u : E) (y : ι → E) : ℝ :=
  A v u + ∑ i, A (y i) (y i)

def testedDensity (N n : ℕ) (c : Coeff ι E) (A : Form E) (r : ℝ) (w : Q ι E) (p : ℝ) : ℝ :=
  (‖w.1‖ ^ 2 + p ^ 2) +
    testedPair A (Gₐ c (column w)) (Gₐ c (column w)) (Gᵢ c (column w)) +
    c.J * testedPair A (c.Z (column w)) (testVector N n c r (c.Z (column w)))
      (transverseColumns N n c (column w))

def testedCost (K L : ℝ) := 2 * L * ((geoCost K + 1) * columnCost K)

theorem testedCost_one (hK : 1 ≤ K) (hL : 1 ≤ L) : 1 ≤ testedCost K L :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le one_le_two hL)
    (one_le_mul_of_one_le_of_one_le ((geoCost_one hK).trans (le_add_of_nonneg_right zero_le_one))
      (columnCost_one hK))

/-- Replace the geometric scalar squares by the geometric column
squares. Their state error is charged to the strip density only once. -/
theorem euclidean_compare (N n : ℕ) (w : Q ι E) (p : ℝ)
    (h : Bounds c a K) (ha : 0 < a) (hl : Lower c a) (hJ : 0 < c.J) (hi : c.J ≤ 1)
    (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hv : c.ℓ w.2.2.1 = 0) (hw : ∀ i, c.ℓ (w.2.2.2 i) = 0)
    (hRi : ∀ i, c.ℓ (c.Ri i) = 0) (hsum : (∑ i, ‖c.Ri i‖ ^ 2) ≤ K) :
    Compare ((geoCost K + 1) * columnCost K)
      (euclideanDensity N n c w p) (density N n c.J w p) := by
  let S := c.J * (‖c.Z (column w)‖ ^ 2 + Equivalence.sq (transverseColumns N n c (column w)))
  have hs : 0 ≤ S := mul_nonneg hJ.le (add_nonneg (sq_nonneg _) (sq_nonnegative _))
  have hp : 0 ≤ ‖w.1‖ ^ 2 + p ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg := geoCost_one h.one
  have ht := column_compare N n w p h ha hl hJ hi hR hV hv hw
  have he : columnDensity N n c w p = (‖w.1‖ ^ 2 + p ^ 2) + geo w + S := by
    unfold columnDensity S transverseColumns
    rw [base_eq_geo]
    split <;> rfl
  rw [he] at ht
  have hlow := geo_le_gcols w h hR hV hv hw hRi
  have hu := gcols_le w h hJ.le hi hsum
  have hd : geo w + c.J * state w ≤ density N n c.J w p := by
    rw [density, base_eq_geo, add_assoc _ (geo w)]
    refine (le_add_of_nonneg_left hp).trans (le_add_of_nonneg_right ?_)
    split
    · exact div_nonneg (sq_nonnegative _) hJ.le
    · exact le_rfl
  have hx : 0 ≤ density N n c.J w p :=
    (base_nonneg w p).trans (base_le _ _ hJ.le)
  have h1 := hg.trans (le_add_of_nonneg_right zero_le_one)
  refine ⟨one_le_mul_of_one_le_of_one_le h1 ht.one, ?_, ?_⟩
  · have hu' := hu.trans (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hg))
    have hmul := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx ht.one)
      (zero_le_one.trans hg)
    change (‖w.1‖ ^ 2 + p ^ 2) + gcols c (column w) + S ≤ _
    linarith only [hu', ht.forward, hmul, geo_nonneg w]
  · rw [mul_comm (geoCost K + 1), mul_assoc]
    refine ht.reverse.trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans ht.one))
    change _ ≤ (geoCost K + 1) * ((‖w.1‖ ^ 2 + p ^ 2) + gcols c (column w) + S)
    linarith only [hlow, hp, hs, gcols_nonneg c (column w), le_mul_of_one_le_left hp hg,
      le_mul_of_one_le_left hs hg]

omit [Fintype ι] in
/-- A relative half-square bound on the perturbation gives the two
multiplier inequalities used in the paper. -/
theorem test_range (h : ∀ v, |r * A v (c.M v)| ≤ A v v / 2) (v : E) :
    A v v / 2 ≤ A v (v - r • c.M v) ∧ A v (v - r • c.M v) ≤ 3 / 2 * A v v := by
  rw [map_sub, map_smul, smul_eq_mul]
  obtain ⟨hl, hu⟩ := abs_le.mp (h v)
  constructor <;> linarith only [hl, hu]

theorem form_nonneg (hA : ∀ v, Compare L (A v v) (‖v‖ ^ 2)) (v : E) : 0 ≤ A v v := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (hA v).one)
  rw [mul_zero]
  exact (sq_nonneg _).trans (hA v).reverse

omit [Fintype ι] in
/-- The squared operator bound on r M suffices. Test positivity on the
sum and difference of v/2 and r Mv to bound the mixed product. -/
theorem test_range_of_square (hA : ∀ v, Compare L (A v v) (‖v‖ ^ 2))
    (hs : ∀ x y, A x y = A y x)
    (hm : ∀ v, A (r • c.M v) (r • c.M v) ≤ A v v / 4) (v : E) :
    A v v / 2 ≤ A v (v - r • c.M v) ∧ A v (v - r • c.M v) ≤ 3 / 2 * A v v := by
  apply test_range
  intro z
  let u := r • c.M z
  have hu : A u u ≤ A z z / 4 := hm z
  have hp := form_nonneg hA ((1/2 : ℝ) • z + u)
  have hn := form_nonneg hA ((1/2 : ℝ) • z - u)
  simp only [map_add, map_sub, map_smul, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, hs u z] at hp hn
  rw [← smul_eq_mul, ← map_smul]
  change |A z u| ≤ _
  exact abs_le.mpr ⟨by linarith only [hp, hu], by linarith only [hn, hu]⟩

theorem plain_test (hA : ∀ v, Compare L (A v v) (‖v‖ ^ 2)) (v : E) :
    Compare 2 (A v v) (A v v) := by
  have h := le_mul_of_one_le_left (form_nonneg hA v) one_le_two
  exact ⟨one_le_two, h, h⟩

theorem pair_compare (hA : ∀ v, Compare L (A v v) (‖v‖ ^ 2)) (v u : E) (y : ι → E)
    (ht : Compare 2 (A v u) (A v v)) :
    Compare (2 * L) (testedPair A v u y) (‖v‖ ^ 2 + Equivalence.sq y) := by
  have hs : 0 ≤ ∑ i, A (y i) (y i) := Finset.sum_nonneg fun i _ => form_nonneg hA _
  exact (ht.add hs).trans ((hA v).add_pair (Compare.sum (hA v).one fun i => hA (y i)))

/-- Use the multiplier only at lower orders. The comparison for the
geometric columns is the same at every order. -/
theorem tested_euclidean (N n : ℕ) (w : Q ι E) (p : ℝ) (hJ : 0 ≤ c.J)
    (hA : ∀ v, Compare L (A v v) (‖v‖ ^ 2))
    (ht : ∀ v, A v v / 2 ≤ A v (v - r • c.M v) ∧ A v (v - r • c.M v) ≤ 3 / 2 * A v v) :
    Compare (2 * L) (testedDensity N n c A r w p) (euclideanDensity N n c w p) := by
  have htest (v : E) : Compare 2 (A v (testVector N n c r v)) (A v v) := by
    unfold testVector
    split
    · exact plain_test hA v
    · obtain ⟨hl, hu⟩ := ht v
      refine ⟨one_le_two, ?_, ?_⟩
      · linarith only [hu, form_nonneg hA v]
      · linarith only [hl]
  have hg := pair_compare hA (Gₐ c (column w)) _ (Gᵢ c (column w)) (plain_test hA _)
  have hu := pair_compare hA (c.Z (column w)) _ (transverseColumns N n c (column w)) (htest _)
  exact (hg.add_left (add_nonneg (sq_nonneg ‖w.1‖) (sq_nonneg p))).add_pair (hu.scale hJ)

theorem tested_compare (N n : ℕ) (w : Q ι E) (p : ℝ)
    (h : Bounds c a K) (ha : 0 < a) (hl : Lower c a) (hJ : 0 < c.J) (hi : c.J ≤ 1)
    (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0)
    (hv : c.ℓ w.2.2.1 = 0) (hw : ∀ i, c.ℓ (w.2.2.2 i) = 0)
    (hRi : ∀ i, c.ℓ (c.Ri i) = 0) (hsum : (∑ i, ‖c.Ri i‖ ^ 2) ≤ K)
    (hA : ∀ v, Compare L (A v v) (‖v‖ ^ 2))
    (ht : ∀ v, A v v / 2 ≤ A v (v - r • c.M v) ∧ A v (v - r • c.M v) ≤ 3 / 2 * A v v) :
    Compare (testedCost K L) (testedDensity N n c A r w p) (density N n c.J w p) :=
  (tested_euclidean N n w p hJ.le hA ht).trans
    (euclidean_compare N n w p h ha hl hJ hi hR hV hv hw hRi hsum)

variable {Ω : Type*} [TopologicalSpace Ω]

/-- A compact family of positive definite forms has one comparison
constant. Bound both the square and its reciprocal on unit vectors.
The proof also covers a zero dimensional state space. -/
theorem form_compare [CompactSpace Ω] [FiniteDimensional ℝ E]
    {A : Ω → Form E} (hc : Continuous A) (hp : ∀ x v, v ≠ 0 → 0 < A x v v) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ x v, Compare L (A x v v) (‖v‖ ^ 2) := by
  let S := (Set.univ : Set Ω) ×ˢ Metric.sphere (0 : E) 1
  let F (p : Ω × E) : ℝ := A p.1 p.2 p.2
  have hS : IsCompact S := isCompact_univ.prod (isCompact_sphere _ _)
  have hF : Continuous F :=
    ((hc.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hpos (p : Ω × E) (h : p ∈ S) : 0 < F p := by
    refine hp _ _ (norm_ne_zero_iff.mp ?_)
    exact (mem_sphere_zero_iff_norm.mp h.2).trans_ne one_ne_zero
  obtain ⟨B, hb⟩ := hS.exists_bound_of_continuousOn
    (hF.continuousOn.sup (hF.continuousOn.inv₀ (fun p h => (hpos p h).ne')))
  let L := max 1 B
  have hl : 1 ≤ L := le_max_left _ _
  refine ⟨L, hl, ?_⟩
  intro x v
  by_cases hv : v = 0
  · subst v
    exact ⟨hl, by simp, by simp⟩
  have hn := norm_pos_iff.mpr hv
  let w := ‖v‖⁻¹ • v
  have hw : (x, w) ∈ S := by
    refine ⟨Set.mem_univ _, mem_sphere_zero_iff_norm.mpr ?_⟩
    change ‖‖v‖⁻¹ • v‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  have hb' : max (F (x, w)) (F (x, w))⁻¹ ≤ L :=
    (le_abs_self _).trans ((hb (x, w) hw).trans (le_max_right _ _))
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hb'
  have hu : Compare L (A x w w) 1 := by
    refine ⟨hl, by rw [mul_one]; exact h₁, ?_⟩
    rw [← one_div] at h₂
    exact (div_le_iff₀ (hpos _ hw)).mp h₂
  have hvw : ‖v‖ • w = v := by
    unfold w
    rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have he : ‖v‖ ^ 2 * A x w w = A x v v := calc
    _ = A x (‖v‖ • w) (‖v‖ • w) := by
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_assoc, pow_two]
    _ = _ := by rw [hvw]
  have hs := hu.scale (sq_nonneg ‖v‖)
  rwa [he, mul_one] at hs

theorem testedPair_cont {A : Ω → Form E} {v u : Ω → E} {y : Ω → ι → E}
    (hA : Continuous A) (hv : Continuous v) (hu : Continuous u)
    (hy : ∀ i, Continuous (fun z => y z i)) :
    Continuous (fun z => testedPair (A z) (v z) (u z) (y z)) :=
  ((hA.clm_apply hv).clm_apply hu).add
    (continuous_finset_sum _ fun i _ => (hA.clm_apply (hy i)).clm_apply (hy i))

/-- Continuity on a regular slice suffices for integration, even at
the top order where the transverse vector includes k / J. -/
theorem tested_cont {J r : Ω → ℝ} {c : Ω → Coeff ι E} {A : Ω → Form E}
    {w : Ω → Q ι E} {p : Ω → ℝ} (N n : ℕ)
    (hc : ColumnSlice J c a K) (hRi : ∀ i, Continuous (fun z => (c z).Ri i))
    (hj : Continuous J) (hne : ∀ z, J z ≠ 0) (hA : Continuous A) (hr : Continuous r)
    (hw : Continuous w) (hp : Continuous p) :
    Continuous (fun z => testedDensity N n (c z) (A z) (r z) (w z) (p z)) := by
  have hJ : Continuous (fun z => (c z).J) := by simpa only [hc.spacing] using hj
  have hk (i : ι) : Continuous (fun z => (column (w z)).k i) :=
    (continuous_apply i).comp hw.snd.fst.snd
  have hy (i : ι) : Continuous (fun z => (c z).Y (column (w z)) i) :=
    ((continuous_apply i).comp hw.snd.snd.snd).sub ((hk i).smul hc.V)
  have hz : Continuous (fun z => (c z).Z (column (w z))) :=
    (hc.M.clm_apply hw.snd.snd.fst).add
      (continuous_finset_sum _ fun i _ => (hc.C i).clm_apply (hy i))
  have ht : Continuous (fun z => testVector N n (c z) (r z) ((c z).Z (column (w z)))) := by
    unfold testVector
    by_cases he : n = N
    · simp only [if_pos he]
      exact hz
    · simp only [if_neg he]
      exact hz.sub (hr.smul (hc.M.clm_apply hz))
  have hb (i : ι) : Continuous (fun z => transverseColumns N n (c z) (column (w z)) i) := by
    unfold transverseColumns
    by_cases he : n = N
    · simp only [if_pos he]
      exact (hy i).sub (((hk i).div hJ (fun z => (hc.spacing z).trans_ne (hne z))).smul hc.R)
    · simp only [if_neg he]
      exact hy i
  have hx : Continuous (fun z => Xa (c z) (column (w z))) :=
    (hJ.smul hw.snd.snd.fst).add (continuous_finset_sum _ fun i _ => (hk i).smul (hRi i))
  have ha : Continuous (fun z => Gₐ (c z) (column (w z))) :=
    (hJ.smul hx).sub (hw.snd.fst.fst.smul hc.R)
  have hi (i : ι) : Continuous (fun z => Gᵢ (c z) (column (w z)) i) :=
    (hJ.smul (hy i)).sub ((hk i).smul hc.R)
  unfold testedDensity
  refine (((hw.fst.norm.pow 2).add (hp.pow 2)).add ?_).add (hJ.mul ?_)
  · exact testedPair_cont hA ha ha hi
  · exact testedPair_cont hA hz ht hb

end
end Cusp.StripNorm
