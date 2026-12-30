import MHDFourCusp.EntranceTimeAllRows
import MHDFourCusp.TiltedGeometryRowWork

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart D Axis dy)
open Divergence (dt)
open scoped ContDiff

/-- On the actual entrance word, the geometric time contribution
contains the same explicit spacing derivative as the state balance.
The remaining coefficient derivative is left in the full row vector,
not another spacing term or a separately chosen test column. -/
theorem entrance_geometric_time_split
    (q : Chart) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (α : Word) (ht : t dt = 1)
    (hInv : ∀ᶠ y in 𝓝 x, g y ≠ 0 ∧
      g (PressureRows.clockChange t dt g y) = g y)
    (h : PressureWord.Smooth q (affineClock t d₀ g x))
    (hq : ContDiffAt ℝ ∞ (state q ∘ affineClock t d₀ g) x)
    (hg : ContDiffAt ℝ ∞ g x)
    (ha : ∀ i : Axis, ContDiffAt ℝ ∞ (fun y => t y * D (dy i) g y) x) :
    let F := affineClock t d₀ g
    let z := state q ∘ F
    let a := fun y (i : Axis) => t y * D (dy i) g y
    let c := Top.c q (F x)
    let A := Top.A q (F x)
    let u := Top.entranceWordColumn q t d₀ g α (F x)
    let w := jet α z x
    let rest := q.J (F x) • step none (fun y => actualTimeRowsSlope q.e (z y) (g y) (a y) w) x +
      step none (fun y => actualTimeRows q.e (atSpacing (z y) 0) (g y) (a y) w) x
    geomRowWork c A u (g x • (-(α.count none : ℝ) •
      step none (entrancePressureOperator q t d₀ g) x (Pi.single none w))) =
      (-(α.count none : ℝ) * D dt (q.J ∘ F) x) *
        GeoFlux.source c A u (explicitJTimeRows c (clockInput (a x) u)) +
      (-(α.count none : ℝ) * g x) * geomRowWork c A u rest := by
  intro F z a c A u w rest
  have hSplit := entrance_all_time_rows_signed q t d₀ g x α ht hInv h hq hg ha
  dsimp only at hSplit
  rw [hSplit, map_add, map_smul, map_smul, geomRowWork_assemble]
  rfl

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_geometric_time_split
