import ActualRows
import TransportFlux
import GeoFlux

/-!
# Transport and geometric flux frames on a graph

Both fluxes use the column curves through the same graph point. For the
transport flux we also differentiate the spacing and the transverse drift.
The geometric flux uses the principal matrices and their symmetries.
-/
namespace Cusp.StripNorm.AtPoint

open Frame

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}
  (h : AtPoint e t a y b q r φ l U A U₀ S x)

include h

theorem transport_frame (α : List κ) :
    TransportFlux.Frame (b.coeff (q x)) (lines e t a y b q r α x)
      (S (q x)) (lineSymm e t a y S q x) := by
  have hf := h.frame α
  refine ⟨lines_coeff e t a y b q r α x, hf.center, hf.symm,
    lineSymm_diff e t a y h.graph h.metric, ?_, lines_diffσ e t a y r α h.regular h.graph .a, ?_⟩
  · intro ν
    exact (geometric_realizes e t a y α h.regular h.graph h.ref ν).dJ.differentiableAt
  · intro i
    exact (along_graph (F := ℝ) (x := x) (A := fun z => (b.coeff z).d i)
      e (y i) h.graph ((h.regular.smooth.d i).differentiableAt (by simp))).differentiableAt

theorem geo_frame (α : List κ) :
    GeoFlux.Frame (b.coeff (q x)) (lines e t a y b q r α x)
      (S (q x)) (lineSymm e t a y S q x) := by
  have hf := h.frame α
  exact ⟨hf.center, hf.symm, hf.normal, hf.transverse, lineSymm_diff e t a y h.graph h.metric,
    lines_diffM e t a y r α h.regular h.graph .a,
    lines_diffσ e t a y r α h.regular h.graph .a,
    fun i => lines_diffD e t a y r α h.regular h.graph (.y i) i⟩

end Cusp.StripNorm.AtPoint

namespace Cusp.StripNorm
open Chain Frame
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}

set_option maxHeartbeats 500000 in
/-- The geometric terms in the energy have the same signed spatial
flux at every order. In particular there is no derivative of a
column divided by J in the following formula. -/
theorem AtPoint.geometry (h : AtPoint e t a y b q r φ l U A U₀ S x) (α : List κ) :
    let F := GeoFlux.totalFlux (lines e t a y b q r α x) (lineSymm e t a y S q x)
    let c := b.coeff (q x)
    let u := column (mixed e α (q - r) x)
    let Δ := lineVariation e t a y b q x
    let P := GeoFlux.forms c (S (q x)) (lines e t a y b q r α x) (lineSymm e t a y S q x)
    DifferentiableAt ℝ (F .t) 0 ∧
      deriv (F .t) 0 = GeoFlux.source c (S (q x)) u (rowError (b.coeff (q x)) (lineData e t a y q r α x)) +
        GeoFlux.coefficients P c Δ u -
        (deriv (F .a) 0 + ∑ i, deriv (F (.y i)) 0) := by
  have hg := geometric_realizes e t a y α h.regular h.graph h.ref
  have he := GeoFlux.total (h.raw α) h.chart.kernel.self_of_nhds h.polar _ _ _ hg _ _ (h.geo_frame α)
  have h₁ := (GeoFlux.spacing_rule (h.raw α) h.chart.kernel.self_of_nhds h.polar hg
    (h.geo_frame α)).1 .t
  have h₂ (i : ι) := (GeoFlux.slope_rule (h.raw α) h.chart.kernel.self_of_nhds h.polar hg
    (h.geo_frame α) i).1 .t
  let G := fun i => GeoFlux.slopeFlux (lines e t a y b q r α x) (lineSymm e t a y S q x) i .t
  have hsum := HasDerivAt.sum (u := Finset.univ) (A := G)
    (A' := fun i => deriv (G i) 0) (fun i _ => (h₂ i).hasDerivAt)
  unfold ColumnFlux.divergence at he
  rw [add_assoc, ← eq_sub_iff_add_eq] at he
  exact ⟨(h₁.hasDerivAt.add hsum).differentiableAt,he⟩

end
end Cusp.StripNorm
