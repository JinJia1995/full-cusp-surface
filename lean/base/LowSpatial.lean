import LowVolume
import GeoChart
import FluxContinuous

/-!
# Spatial fluxes for the lower orders

Only Y has a transverse flux. The transverse derivative of Z stays in
the tested equation because its matrix need not be symmetric.
-/
namespace Cusp.StripNorm
open Frame Chain Column Geometric LocalEnergy
open scoped ContDiff
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E} {ν : ℝ}

def lowerPair (c : Coeff ι E) (A : Form E) (w : Q ι E) (h : ℝ) : Dir ι → ℝ
  | .a =>
    let u := column w
    let Z := c.Z u
    let V := Z - h • c.M Z
    (c.J * c.σ * A V Z + A V (c.M Z)) + c.J * c.σ * TransportFlux.square c u A
  | .y i => -(c.J * c.d i) * TransportFlux.square c (column w) A
  | .t => 0

def chartLower (e : κ → D) (q r : D → Q ι E) (b : Normal.Symbols ι E)
    (S : Q ι E → Form E) (η : D → ℝ) (α : List κ) (n : Dir ι) (x : D) : ℝ :=
  lowerPair (b.coeff (q x)) (S (q x)) (mixed e α (q-r) x) (η x) n

def lowerDivergence (e : κ → D) (a : κ) (y : ι → κ) (q r : D → Q ι E)
    (b : Normal.Symbols ι E) (S : Q ι E → Form E) (η : D → ℝ) (α : List κ) (x : D) : ℝ :=
  (directional e a (chartLower e q r b S η α .a) x +
    ∑ i, directional e (y i) (chartLower e q r b S η α (.y i)) x) +
  (directional e a (chartGeoFlux e q r b S α .a) x +
    ∑ i, directional e (y i) (chartGeoFlux e q r b S α (.y i)) x)

def localLower (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (S : Q ι E → Form E)
    (x : D) (ν : ℝ) (p : LowTest.Point f) (α : List κ) : ℝ :=
  let c := b.coeff (q x)
  let u := column (mixed e α (q-r) x)
  p.χ ^ 2 * p.j.lowSources ν c u (rowError c (lineData e t a y q r α x))
    (lineChange e t a y b q x) (lines e t a y b q r α x) (lineSymm e t a y S q x)

end
end Cusp.StripNorm
