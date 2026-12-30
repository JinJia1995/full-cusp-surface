import MHDFourCusp.PressureTop
import MHDFourCusp.TiltedFluxPullback

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart)
open PressureEnergy (Dir Col Flux line along_line)
open scoped ContDiff

/-- Use an arbitrary physical-coordinate representation of the column,
not a jet differentiated in the physical clock. In the tilted application
the input is the pulled word composed with the inverse clock map. -/
def columnCurrent (q : Chart) (H : Point → Col) : Flux := fun j x =>
  matrix q j x ((base q).Z H x) ((base q).Z H x) +
    ∑ i, matrix q j x (Corrected.B (c q x) (H x) i) (Corrected.B (c q x) (H x) i)

theorem columnCurrent_line (q : Chart) (H : Point → Col) (x : Point) (j : Dir) :
    (fun r => columnCurrent q H j (line x j r)) =
      ColumnFlux.totalFlux ((base q).curve H x) ((base q).S x) j := rfl

theorem arbitrary_column_balance (q : Chart) (H : Point → Col) (x : Point)
    (h : PressureWord.Smooth q x) (hH : (base q).Smooth H x) :
    let b := (base q).curve H x
    let S := (base q).S x
    let Z := (base q).Z H x
    let B := Corrected.B (c q x) (H x)
    ColumnFlux.divergence (fun j r => columnCurrent q H j (line x j r)) =
      2 * A q x Z ((c q x).JL (fun j => deriv (b j).Z 0)) +
      (∑ i, 2 * A q x (B i) ((c q x).JL (fun j => deriv (Corrected.Bcurve (b j) i) 0))) +
      ColumnFlux.defect b S Z + ∑ i, ColumnFlux.defect b S (B i) := by
  let b := (base q).curve H x
  let S := (base q).S x
  have hf : ColumnFlux.Frame (c q x) b (A q x) S := by
    refine ⟨?_,metric_comm _, ?_, ?_, ?_⟩
    · intro j
      unfold S PressureEnergy.Graph.S
      rw [PressureEnergy.line_zero]
      rfl
    · intro u w
      exact (metric_comm _ _ _).trans (PressureEnergy.normal_adj h.valid.ambient w u)
    · intro i u w
      exact (metric_comm _ _ _).trans (symbol_adj i.succ h.valid.ambient w u)
    · intro j
      exact along_line (F := matrix q j) ((h.matrix_reg j).differentiableAt le_rfl) j
  have he : (fun j r => columnCurrent q H j (line x j r)) = ColumnFlux.totalFlux b S := by
    funext j
    exact columnCurrent_line q H x j
  dsimp only
  rw [he]
  exact ColumnFlux.total h.valid.positive (H x) (PressureEnergy.Graph.diff H x)
    ((base q).change x) b hH.realizes (dR q x) (dJ q x)
    (fun j => (along_line (h.valid.R_D 0).diff j).hasDerivAt)
    (fun j => (along_line (h.valid.J_D 0).diff j).hasDerivAt)
    (A q x) S hf

end MHDFourCusp.MHD.PressureWord.Top
