import ActualRows
import ChartParts
import TopTest

/-!
# Identification of the last-order energy and its rate

The top-order jet uses the graph derivatives in every direction.
Only the local part L of the row error remains to be selected. This
choice affects the estimates, but not the tested density or its rate.
-/
namespace Cusp.TopTest.Jet
open Column ColumnFlux Corrected LocalEnergy
noncomputable section
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem time_diff (j : Jet ι E) : DifferentiableAt ℝ (j.flux .t) 0 := by
  have hF := line_rule j.frame (fun κ => (j.curves κ).coeff)
    (fun κ => (j.b κ).Z) (j.c.Z j.u)
    (fun κ => by
      change ((j.b κ).coeff 0).Z ((j.b κ).data 0) = j.c.Z j.u
      rw [(j.curves κ).coeff, (j.curves κ).data])
    (fun κ => (j.curves κ).derivZ.differentiableAt) .t
  let G := fun i => quadratic j.b j.S (fun κ => Bcurve (j.b κ) i) .t
  have hG (i : ι) : DifferentiableAt ℝ (G i) 0 :=
    (line_rule j.frame (fun κ => (j.curves κ).coeff)
      (fun κ => Bcurve (j.b κ) i) (B j.c j.u i)
      (fun κ => by
        change B ((j.b κ).coeff 0) ((j.b κ).data 0) i = B j.c j.u i
        rw [(j.curves κ).coeff, (j.curves κ).data])
      (fun κ => (hasDerivAt_B j.positive (j.curves κ) (j.derivR κ)
        (j.derivJ κ) i).differentiableAt) .t).differentiableAt
  have hsum := HasDerivAt.sum (u := Finset.univ) (A := G)
    (A' := fun i => deriv (G i) 0) (fun i _ => (hG i).hasDerivAt)
  exact (hF.add hsum).differentiableAt
end
end Cusp.TopTest.Jet

namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
open Column
variable [DecidableEq κ]

set_option maxHeartbeats 650000 in
def AtPoint.jet (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (ψ : D → ℝ) (α : List κ) (ξ : ℝ) (L : Coupling.Pieces ι E) : TopTest.Jet ι E where
  c := b.coeff (q x)
  u := column (mixed e α (q - r) x)
  x := lineData e t a y q r α x
  e := rowError (b.coeff (q x)) (lineData e t a y q r α x)
  δ := lineChange e t a y b q x
  b := lines e t a y b q r α x
  dR ν := (lineVariation e t a y b q x ν).R
  dJ ν := (lineVariation e t a y b q x ν).J
  A := S (q x)
  S := lineSymm e t a y S q x
  p := α.count t
  L := L
  F :=
    let g := rowError (b.coeff (q x)) (lineData e t a y q r α x)
    let dJ := (lineVariation e t a y b q x .t).J
    ⟨g.v - (-(α.count t : ℝ) * dJ) • (column (mixed e α (q - r) x)).v - L.v,
      fun i => g.compat i - L.compat i,fun i => g.k i - L.k i⟩
  χ := ξ
  geo := ξ ^ 2 * baseSquare e q r φ ψ b S α x
  geoRate := ξ ^ 2 * deriv (baseSquare e q r φ ψ b S α ∘ FromGraph.line x (e t)) 0
  raw := h.raw α
  positive := h.positive
  kernel := h.chart.kernel.self_of_nhds
  polar := h.polar
  curves := column_realizes e t a y α h.regular h.graph h.ref
  derivR ν := (geometric_realizes e t a y α h.regular h.graph h.ref ν).dR
  derivJ ν := (geometric_realizes e t a y α h.regular h.graph h.ref ν).dJ
  normR := h.chart.normalized.self_of_nhds
  normV := (h.chart.fixed h.graph h.positive.ne').self_of_nhds
  normW := (h.chart.columns h.graph h.ref h.positive.ne' α).2
  split := split_error _ _ _ _ L
  frame := h.frame α
  pos := h.nonneg
  geoPos := mul_nonneg (sq_nonneg ξ) (baseSquare_nonneg e q r φ ψ b S α x h.nonneg)

omit [DecidableEq κ] in
theorem top_line (e : κ → D) (t a : κ) (y : ι → κ)
    (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (q r : D → Q ι E) (φ ψ η : D → ℝ) (x : D) (α : List κ)
    (ha : α.length = N) (s : ℝ) :
    chartSquare N e q r φ ψ b S η α (FromGraph.line x (e t) s) =
      baseSquare e q r φ ψ b S α (FromGraph.line x (e t) s) +
        ColumnFlux.totalFlux (lines e t a y b q r α x) (lineSymm e t a y S q x) .t s := by
  rw [ColumnFlux.density]
  simp only [chartSquare, testedDensity, testVector, transverseColumns, if_pos ha]
  rfl

set_option maxHeartbeats 600000 in
theorem ChartPatch.top (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
    (ht : τ ∈ Icc t₀ t₁) (z : Ω) (h : AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) (ha : α.length = N) (L : Coupling.Pieces ι E) :
    (w.word N α).val τ z = (h.jet ψ α (χ z) L).value ∧
      (w.word N α).rate τ z = (h.jet ψ α (χ z) L).rate :=
  w.parts N α ht z (h.jet ψ α (χ z) L).time_diff
    (Filter.Eventually.of_forall (top_line e t a y b S q r φ ψ η (X τ z) α ha))

end
end Cusp.StripNorm
