import GeoRange
import GeoFormCost
import GraphFirstSize
import SpacingLines

/-!
# Geometric coefficient terms on actual slices

The graph and the metric are evaluated on the same coordinate lines
as in the signed geometric flux identity. All constants are selected
before the time and derivative word. Only the spacing estimate uses
the two-sided line segments in the region where J is small.
-/
namespace Cusp.StripNorm.Window
open MeasureTheory Set Frame Chain
open scoped ContDiff

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ M H radius B₀ j width : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

/-- The setup records the primitive coefficients, the differentiated
forms and the spatial slope bound separately. Its constants work for
every word, including the empty word. -/
theorem geo_setup (hk : IsCompact K) (hta : a ≠ t) (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z'))
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀) :
    ∃ P F R : ℝ, 0 ≤ P ∧ 0 ≤ F ∧ 0 ≤ R ∧ ∀ τ ∈ Ico t₀ t₁,
      stripSize m μ J d N e t X (q-r) (φ-ψ) τ ≤ 1 →
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius → ∀ α : List κ,
      GeometryCost.Setup (J τ) (fun z => b.coeff (q (X τ z)))
        (fun z => lineVariation e t a y b q (X τ z))
        (fun z => GeoFlux.forms (b.coeff (q (X τ z))) (S (q (X τ z)))
          (lines e t a y b q r α (X τ z)) (lineSymm e t a y S q (X τ z))) P F R := by
  obtain ⟨P,hP,hg⟩ := geoRange_exists hk w.test.regular (radius+B₀)
  obtain ⟨F,hF,hf⟩ := geoFormCost_exists hk w.test.regular w.metric (radius+B₀) P hP
  obtain ⟨R,hR,hs⟩ := w.spacing_lines radius hj hw seg
  refine ⟨P,F,R,hP,hF,hR,?_⟩
  intro τ ht hsize henv α
  have ht' : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.le⟩
  have hd := w.first_size henv (ref₁ τ ht)
  refine ⟨hP,hF,hR,w.spacing τ ht',?_,?_,?_⟩
  · intro z
    exact hg.at_graph w.graph (w.here τ ht' z) (hd z) t a y
      ((w.slab.jpos τ ht' z).le.trans_eq (w.spacing τ ht' z).symm)
      ((w.spacing τ ht' z).trans_le (w.slab.upper τ ht' z))
  · exact fun z => hf.at_graph w.graph (w.here τ ht' z) (hd z) t a y r α
  · exact hs a hta ⟨τ,ht',hsize,henv⟩

/-- The coefficient contribution from all geometric columns is paid for
by the strip density of this word, with only a half power of the minimum
spacing. No order restriction on the word enters the pointwise proof. -/
theorem geo_coefficients (p : NormalRows.Region b K W)
    (hta : a ≠ t) (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z'))
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Ico t₀ t₁,
      stripSize m μ J d N e t X (q-r) (φ-ψ) τ ≤ 1 →
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius → ∀ (α : List κ) (z : Ω),
      |GeoFlux.coefficients (GeoFlux.forms (b.coeff (q (X τ z))) (S (q (X τ z)))
        (lines e t a y b q r α (X τ z)) (lineSymm e t a y S q (X τ z)))
        (b.coeff (q (X τ z))) (lineVariation e t a y b q (X τ z))
        (column (mixed e α (q-r) (X τ z)))| ≤
      L * μ τ ^ (-(1:ℝ)/2) * density N α.length (J τ z)
        (mixed e α (q-r) (X τ z)) (mixed e α (φ-ψ) (X τ z)) := by
  obtain ⟨P,F,R,hP,hF,hR,hu⟩ := w.geo_setup (radius := radius) p.compact hta hj hw seg ref₁
  refine ⟨GeometryCost.multiplier ι P F R, GeometryCost.multiplier_nonneg ι hP hF hR, ?_⟩
  intro τ ht hsize henv α z
  have ht' : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.le⟩
  have h1 := (w.slab.lower τ ht' z).trans (w.slab.upper τ ht' z)
  exact (hu τ ht hsize henv α).coefficients (w.slab.pos τ ht') h1 (w.slab.lower τ ht')
    z N α.length (mixed e α (q-r) (X τ z)) (mixed e α (φ-ψ) (X τ z))

/-- On a fixed time window, compactness also supplies the reference bound. -/
theorem uniform_geo (radius : ℝ) (p : NormalRows.Region b K W)
    (hta : a ≠ t) (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z')) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Ico t₀ t₁,
      stripSize m μ J d N e t X (q-r) (φ-ψ) τ ≤ 1 →
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius → ∀ (α : List κ) (z : Ω),
      |GeoFlux.coefficients (GeoFlux.forms (b.coeff (q (X τ z))) (S (q (X τ z)))
        (lines e t a y b q r α (X τ z)) (lineSymm e t a y S q (X τ z)))
        (b.coeff (q (X τ z))) (lineVariation e t a y b q (X τ z))
        (column (mixed e α (q-r) (X τ z)))| ≤
      L * μ τ ^ (-(1:ℝ)/2) * density N α.length (J τ z)
        (mixed e α (q-r) (X τ z)) (mixed e α (φ-ψ) (X τ z)) := by
  obtain ⟨B₀,hB⟩ := w.reference_order 1
  exact w.geo_coefficients (radius := radius) (B₀ := B₀) p hta hj hw seg
    (fun s hs z i => hB [i] (by simp) s ⟨hs.1,hs.2.le⟩ z)

end Cusp.StripNorm.Window
