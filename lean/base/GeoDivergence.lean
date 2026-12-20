import GeoChart

/-!
# Spatial divergence and the remaining terms on a chart

The geometric and state fluxes occur with the same sign. Keeping their
derivatives separate allows spatial integration of each component
before combining the two boundary terms.
-/

namespace Cusp.StripNorm
open Chain Frame Column MeasureTheory Set
open scoped ContDiff
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

def chartDivergence (e : κ → D) (t a : κ) (y : ι → κ) (q r : D → Q ι E)
    (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E) (α : List κ) (x : D) : ℝ :=
  (directional e (direction t a y .a) (chartGeoFlux e q r b S α .a) x +
    ∑ i, directional e (y i) (chartGeoFlux e q r b S α (.y i)) x) +
  (directional e a (chartFlux e q r b S α .a) x +
    ∑ i, directional e (y i) (chartFlux e q r b S α (.y i)) x)

theorem AtPoint.remainder_identity (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (α : List κ) (hf : ContDiff ℝ ∞ (φ-ψ)) (hS : ContDiffAt ℝ 1 S (q x))
    (hNorm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2)) :
    let c := b.coeff (q x)
    let u := column (mixed e α (q-r) x)
    let Δ := lineVariation e t a y b q x
    let P := GeoFlux.forms c (S (q x)) (lines e t a y b q r α x) (lineSymm e t a y S q x)
    chartRemainder e t a y q r φ ψ b S α x =
      directional e t (chartValueSquare e q r φ ψ α) x +
        GeoFlux.source c (S (q x)) u (rowError c (lineData e t a y q r α x)) +
        GeoFlux.coefficients P c Δ u - chartDivergence e t a y q r b S α x := by
  have hg (ν : Dir ι) := chartGeoFlux_smooth e α ν h.graph h.ref h.regular hS
  have eq := (h.geometry α).2
  simp only [chartGeoFlux_line, fun ν => scalar_line e (direction t a y ν) (hg ν)] at eq
  simp only [direction] at eq
  have hv := chartValueSquare_smooth e α (h.graph.sub h.ref) hf hNorm
  have split : directional e t (baseSquare e q r φ ψ b S α) x =
      directional e t (chartValueSquare e q r φ ψ α) x +
      directional e t (chartGeoFlux e q r b S α .t) x := by
    rw [baseSquare_split]
    exact DFunLike.congr_fun (((hv.contDiffAt.differentiableAt le_rfl).hasFDerivAt.add
      ((hg .t).differentiableAt le_rfl).hasFDerivAt).fderiv) (e t)
  dsimp only
  rw [chartRemainder, split, eq, chartDivergence]
  simp only [direction]
  abel

variable {Ω : Type*} [TopologicalSpace Ω]

theorem directional_continuous_chart (e : κ → D) (i : κ) {f : D → ℝ} {Y : Ω → D}
    (hc : Continuous Y) (hh : ∀ z, ContDiffAt ℝ 1 f (Y z)) :
    Continuous (fun z => directional e i f (Y z)) := by
  have he : (fun z => directional e i f (Y z)) =
      fun z => deriv (f ∘ FromGraph.line (Y z) (e i)) 0 :=
    funext fun z => (scalar_line e i (hh z)).symm
  rw [he]
  exact line_deriv_continuous (e i) hc hh

namespace Window
variable [MeasurableSpace Ω] {m : Measure Ω}
  {X : ℝ → Ω → D} {χ : Ω → ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {d N : ℕ}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem remainder_identity (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (α : List κ) (z : Ω) :
    let x := X τ z
    let c := b.coeff (q x)
    let u := column (mixed e α (q-r) x)
    let Δ := lineVariation e t a y b q x
    let P := GeoFlux.forms c (S (q x)) (lines e t a y b q r α x) (lineSymm e t a y S q x)
    chartRemainder e t a y q r φ ψ b S α x =
      directional e t (chartValueSquare e q r φ ψ α) x +
        GeoFlux.source c (S (q x)) u (rowError c (lineData e t a y q r α x)) +
        GeoFlux.coefficients P c Δ u - chartDivergence e t a y q r b S α x :=
  (h z).remainder_identity α w.slab.position (w.metric _ (w.here τ ht z)) w.norm

theorem divergence_continuous (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (α : List κ) :
    Continuous (fun z => chartDivergence e t a y q r b S α (X τ z)) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hg (ν : Dir ι) := directional_continuous_chart e (direction t a y ν) hx fun z =>
    chartGeoFlux_smooth e α ν w.graph w.ref (h z).regular (w.metric _ (w.here τ ht z))
  have hf (ν : Dir ι) := directional_continuous_chart e (direction t a y ν) hx fun z =>
    chartFlux_smooth e α ν w.graph w.ref (h z).regular (w.metric _ (w.here τ ht z))
      (h z).positive.ne'
  exact ((hg .a).add (continuous_finset_sum _ fun i _ => hg (.y i))).add
    ((hf .a).add (continuous_finset_sum _ fun i _ => hf (.y i)))

end Window
end
end Cusp.StripNorm
