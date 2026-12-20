import LineCurves
import MixedChart
import PolarIdentity
import Coupling
import Embedding

/-!
# The differentiated rows on a labelled graph

We evaluate the principal rows on the actual derivatives of a word.
Their residuals are fixed by this choice. The last three rows have
zero residual by commutation of the derivatives of the potentials.
The splitting at top order isolates the coefficient with the exact
time count. An estimate on the remaining terms is a further step.
-/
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
open Column Column.Dir

/-- All five residuals on the right of the commuted equations. -/
def rowError (c : Coeff ι E) (v : Dir ι → Data ι E) : Errors ι E where
  j := c.D₀ (fun ν => (v ν).j) + c.J * c.s (v .a)
  k i := c.D₀ (fun ν => (v ν).k i) + c.J * c.s (v (.y i))
  v := c.J • c.along (fun ν => (v ν).v) + c.M (v .a).v +
    c.J • (∑ i, c.D i (v (.y i)).v) +
    (∑ i, c.C i (∑ j, (v (.y i)).k j • c.Ri j)) +
    c.s (v .a) • c.R - c.J • (∑ i, c.s (v (.y i)) • c.Ri i)
  w i := c.along (fun ν => (v ν).w i) + (∑ j, c.D j ((v (.y j)).w i)) +
    c.M (v (.y i)).v + c.s (v (.y i)) • (c.R + c.J • c.V) -
    (∑ j, (v (.y j)).k i • c.C j c.V)
  compat i := (v .a).w i - c.J • (v (.y i)).v -
    (∑ j, (v (.y i)).k j • c.Ri j) - (v (.y i)).j • c.V

omit [DecidableEq ι] [Fintype ι] in
theorem split_error (g : Errors ι E) (u : Data ι E) (p D : ℝ)
    (L : Coupling.Pieces ι E) :
    Coupling.Split g u p D L
      ⟨g.v - (-p * D) • u.v - L.v,fun i => g.compat i - L.compat i,
        fun i => g.k i - L.k i⟩ :=
  by
    have main (v w z : E) : v = w + z + (v - w - z) := by abel
    exact ⟨main _ _ _,fun i => (sub_add_cancel (g.compat i) (L.compat i)).symm.trans
      (add_comm _ _),fun i => (sub_add_cancel (g.k i) (L.k i)).symm.trans (add_comm _ _)⟩

/-- The spectral identity is imposed near the state and slopes,
since a slope derivative is needed in every transverse direction. -/
structure AtPoint (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (φ : D → ℝ) (l : D →L[ℝ] ℝ) (U : D → E)
    (A : E → E →L[ℝ] E) (U₀ : E) (S : Q ι E → LocalEnergy.Form E) (x : D) : Prop where
  chart : FromGraph.ChartData e t a y b q r φ l U A U₀ x
  graph : ContDiff ℝ ∞ q
  ref : ContDiff ℝ ∞ r
  position : ContDiff ℝ ∞ φ
  regular : b.RegularAt (q x)
  positive : 0 < (q x).2.1.1
  kernel : ∀ᶠ p in 𝓝 (Normal.Symbols.uk (q x)), b.M p (b.R p) = 0
  metric : DifferentiableAt ℝ S (q x)
  nonneg : ∀ v, 0 ≤ S (q x) v v
  symm : ∀ v w, S (q x) v w = S (q x) w v
  normal : ∀ v w, S (q x) v ((b.coeff (q x)).M w) = S (q x) w ((b.coeff (q x)).M v)
  transverse : ∀ i v w, S (q x) v ((b.coeff (q x)).D i w) =
    S (q x) w ((b.coeff (q x)).D i v)

namespace AtPoint
variable (h : AtPoint e t a y b q r φ l U A U₀ S x)
include h

theorem raw (α : List κ) :
    Raw (b.coeff (q x)) (lineData e t a y q r α x) (rowError (b.coeff (q x)) (lineData e t a y q r α x)) := by
  obtain ⟨ha,hk,hw⟩ := h.chart.mixed_rows h.graph h.ref h.position α
  exact ⟨rfl,fun _ => rfl,rfl,fun _ => rfl,fun _ => rfl,ha,hk,hw⟩

theorem polar (i : ι) :
    (b.coeff (q x)).M ((b.coeff (q x)).Ri i) =
      (b.coeff (q x)).C i (b.coeff (q x)).R :=
  h.regular.polar h.chart.physical.shifted h.kernel i

theorem label_derivative (α : List κ) (i j : ι) :
    (b.coeff (q x)).ℓ ((lineData e t a y q r α x (.y i)).w j) = 0 := by
  have h0 := (h.chart.columns h.graph h.ref h.positive.ne' (α ++ [y i])).2 j
  rw [Embedding.mixed_append] at h0
  exact h0

theorem frame (α : List κ) :
    ColumnFlux.Frame (b.coeff (q x)) (lines e t a y b q r α x)
      (S (q x)) (lineSymm e t a y S q x) :=
  lines_frame e t a y r α h.regular h.graph h.metric h.symm h.normal h.transverse

end AtPoint
end
end Cusp.StripNorm
