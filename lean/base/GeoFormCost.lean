import DefectBound
import GeoFlux

/-!
# Common bounds for the geometric flux forms

The regular forms and the reduced normal form depend only on the value
of the graph. Their derivatives along coordinate lines are therefore
bounded by the norms of their differentials times the first derivative
bound B. Taking the maximum on the compact set of graph values gives a
constant before choosing the graph or the derivative word.
-/

namespace Cusp.StripNorm

open Frame Chain Column GeoBounds
open scoped ContDiff
noncomputable section

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {B P C : ℝ}

def geoRegular (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (ν : Dir ι) (z : Q ι E) := GeoFlux.regular (b.coeff z) (S z) ν

def geoNormal (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (z : Q ι E) := GeoFlux.right (S z) (b.coeff z).M

omit [DecidableEq ι] in
theorem geoRight_smooth {z : Q ι E} (hs : ContDiffAt ℝ 1 S z)
    {M : Q ι E → E →L[ℝ] E} (hm : ContDiffAt ℝ ∞ M z) :
    ContDiffAt ℝ 1 (fun w => GeoFlux.right (S w) (M w)) z := by
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip
  have hL := ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1) (E := E →L[ℝ] E)
    (F := (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) L
  have hl : ContDiffAt ℝ 1 (fun w => L (M w)) z :=
    hL.contDiffAt.comp z (hm.of_le (by simp))
  exact ContDiffAt.clm_comp (g := fun w => L (M w)) (f := S) hl hs

theorem geoRegular_smooth {z : Q ι E} (hb : b.RegularAt z) (hs : ContDiffAt ℝ 1 S z)
    (ν : Dir ι) : ContDiffAt ℝ 1 (geoRegular b S ν) z := by
  cases ν with
  | t => exact hs
  | a => exact (hb.smooth.σ.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).smul hs
  | y i => exact geoRight_smooth hs (hb.smooth.D i)

theorem geoNormal_smooth {z : Q ι E} (hb : b.RegularAt z) (hs : ContDiffAt ℝ 1 S z) :
    ContDiffAt ℝ 1 (geoNormal b S) z :=
  geoRight_smooth hs hb.smooth.M

/-- The two coefficients in the differentiated regular and normal forms
are respectively 2 and 3. The extra normal term comes from varying J. -/
def geoFormMajor (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (B P : ℝ) (z : Q ι E) :=
  let A := fun ν => (derivativeNorm (geoRegular b S ν) z * B +
    2 * ‖geoRegular b S ν z‖) * factor P * P
  A .t + A .a + (∑ i, A (.y i)) +
    (derivativeNorm (geoNormal b S) z * B + 3 * ‖geoNormal b S z‖) * P^2

structure GeoFormCost (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (K : Set (Q ι E)) (B P C : ℝ) : Prop where
  nonneg : 0 ≤ P
  regular : ∀ z ∈ K, b.RegularAt z
  metric : ∀ z ∈ K, ContDiffAt ℝ 1 S z
  bound : ∀ z ∈ K, geoFormMajor b S B P z ≤ C

omit [DecidableEq ι] [Fintype ι] in
theorem geoForm_continuous {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {A : X → Y} {T : Set X}
    (h : ∀ z ∈ T, ContDiffAt ℝ 1 A z) (B c : ℝ) :
    ContinuousOn (fun z => derivativeNorm A z * B + c * ‖A z‖) T := by
  have hd : ContinuousOn (derivativeNorm A) T :=
    fun z hz => (derivativeNorm_continuous (h z hz)).continuousWithinAt
  have ha : ContinuousOn A T := fun z hz => (h z hz).continuousAt.continuousWithinAt
  exact (hd.mul continuousOn_const).add (continuousOn_const.mul ha.norm)

theorem geoFormCost_exists (hk : IsCompact K) (hb : ∀ z ∈ K, b.RegularAt z)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z) (B P : ℝ) (hP : 0 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ GeoFormCost b S K B P C := by
  have ha (ν : Dir ι) : ContinuousOn (fun z =>
      (derivativeNorm (geoRegular b S ν) z * B + 2 * ‖geoRegular b S ν z‖) * factor P * P) K := by
    have hc := geoForm_continuous (A := geoRegular b S ν) (T := K)
      (fun z hz => geoRegular_smooth (hb z hz) (hs z hz) ν) B 2
    exact (hc.mul continuousOn_const).mul continuousOn_const
  have hn : ContinuousOn (fun z =>
      (derivativeNorm (geoNormal b S) z * B + 3 * ‖geoNormal b S z‖) * P^2) K := by
    have hc := geoForm_continuous (A := geoNormal b S) (T := K)
      (fun z hz => geoNormal_smooth (hb z hz) (hs z hz)) B 3
    exact hc.mul continuousOn_const
  have hu : ContinuousOn (geoFormMajor b S B P) K :=
    (((ha .t).add (ha .a)).add (continuousOn_finset_sum _ fun i _ => ha (.y i))).add hn
  obtain ⟨C,hC⟩ := hk.bddAbove_image hu
  exact ⟨max 0 C, le_max_left _ _, hP, hb, hs, fun z hz =>
    (hC ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {q : D → Q ι E} {x : D}

omit [DecidableEq ι] in
theorem geoForm_line {F : Q ι E → LocalEnergy.Form E} (hf : ContDiffAt ℝ 1 F (q x))
    (hq : ContDiff ℝ ∞ q) (hd : ∀ i, ‖directional e i q x‖ ≤ B) (i : κ) :
    ‖deriv (fun s => F (q (FromGraph.line x (e i) s))) 0‖ ≤ derivativeNorm F (q x) * B := by
  have h := FromGraph.along e i ((contDiff_infty_iff_fderiv.mp hq).1 x)
  have he := ((hf.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq 0 h
    (show q x = (q ∘ FromGraph.line x (e i)) 0 by simp)).deriv
  exact (congrArg norm he).trans_le (derivativeNorm_bound F (q x) (hd i))

theorem GeoFormCost.at_graph (g : GeoFormCost b S K B P C) (hq : ContDiff ℝ ∞ q)
    (hk : q x ∈ K) (hd : ∀ i, ‖directional e i q x‖ ≤ B)
    (t a : κ) (y : ι → κ) (r : D → Q ι E) (α : List κ) :
    cost (GeoFlux.forms (b.coeff (q x)) (S (q x))
      (lines e t a y b q r α x) (lineSymm e t a y S q x)) P ≤ C := by
  let f := GeoFlux.forms (b.coeff (q x)) (S (q x))
    (lines e t a y b q r α x) (lineSymm e t a y S q x)
  have hb := g.regular _ hk
  have hs := g.metric _ hk
  have hP := g.nonneg
  have hp : 0 ≤ factor P := by unfold factor; positivity
  have ha (ν : Dir ι) : (‖f.dA ν‖ + 2 * ‖f.A ν‖) * factor P * P ≤
      (derivativeNorm (geoRegular b S ν) (q x) * B +
        2 * ‖geoRegular b S ν (q x)‖) * factor P * P := by
    have hv : ‖f.dA ν‖ ≤ derivativeNorm (geoRegular b S ν) (q x) * B :=
      geoForm_line (geoRegular_smooth hb hs ν) hq hd (direction t a y ν)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add hv le_rfl) hp) hP
  have hn : ‖f.dS‖ ≤ derivativeNorm (geoNormal b S) (q x) * B :=
    geoForm_line (geoNormal_smooth hb hs) hq hd a
  refine le_trans ?_ (g.bound _ hk)
  exact add_le_add (add_le_add (add_le_add (ha .t) (ha .a))
    (Finset.sum_le_sum fun i _ => ha (.y i)))
      (mul_le_mul_of_nonneg_right (add_le_add hn le_rfl) (sq_nonneg _))

end
end Cusp.StripNorm
