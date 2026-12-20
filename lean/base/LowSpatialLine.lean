import LowSpatial
import LowSpatialSmooth

/-!
# The lower order flux along spatial lines

At fixed time the time curve contributes its center value to the
translated Z curve. It cancels the value subtracted in the definition
of that curve. The remaining label curve uses the actual coefficients
throughout a neighborhood of the point, so we may differentiate the
flux identity. The transverse flux only involves the Y columns.
-/

namespace Cusp.StripNorm
open Frame Chain Column
open scoped ContDiff Topology

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}
  {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E} {ν : ℝ}
  {p : LowTest.Point f}

theorem LowLink.label_flux (g : LowLink e t a y b q r S η x ν p) (α : List κ) :
    p.j.lowFlux ν (b.coeff (q x)) (column (mixed e α (q-r) x))
      (lines e t a y b q r α x) (lineSymm e t a y S q x) .a =ᶠ[𝓝 0]
      (chartLower e q r b S η α .a ∘ FromGraph.line x (e a)) := by
  have h₀ : (lines e t a y b q r α x .t).Z 0 =
      (b.coeff (q x)).Z (column (mixed e α (q-r) x)) := by
    simp only [Curve.Z, lines, FromGraph.line_zero]
  filter_upwards [g.label] with s hs
  obtain ⟨hJ,hσ,hA,hM,hη⟩ := hs
  simp only [LowTest.Jet.lowFlux, LowTest.Jet.zFlux, LowTest.Jet.zLines,
    add_sub_cancel_right, sub_self, h₀, add_sub_cancel_left,
    LowTest.Jet.test_left, hJ, hσ, hA, hM, hη]
  rfl

theorem LowLink.state_other_eq (g : LowLink e t a y b q r S η x ν p)
    (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hS : ContDiffAt ℝ 1 S (q x)) (hη : ContDiffAt ℝ 1 η x) (α : List κ) :
    stateOther e t a y b q r S x ν p α =
      localLower e t a y b q r S x ν p α +
        -(p.χ ^ 2 * lowerDivergence e a y q r b S η α x) := by
  have hs (n : Dir ι) := chartLower_smooth e α n h.graph h.ref h.regular hS hη
  have ha := (g.label_flux α).deriv_eq.trans (scalar_line e a (hs .a))
  have hy (i : ι) :
      deriv (p.j.lowFlux ν (b.coeff (q x)) (column (mixed e α (q-r) x))
        (lines e t a y b q r α x) (lineSymm e t a y S q x) (.y i)) 0 =
        directional e (y i) (chartLower e q r b S η α (.y i)) x :=
    scalar_line e (y i) (hs (.y i))
  simp only [stateOther, localLower, lowerDivergence, ha, hy]
  rw [sub_sub, mul_sub, sub_eq_add_neg]

end Cusp.StripNorm
