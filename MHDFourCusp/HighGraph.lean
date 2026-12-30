import MHDFourCusp.HighUnits

/-!
# The fixed label row in the centered chart

For an augmented field (U,Y), the label is read from Y alone.
Differentiating the label identity in the normal direction first
proves that the denominator in the graph rate cannot vanish.
Only smoothness at the center is needed for the local identities.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology FromGraph
open MHD
open MHD.PressureWord (Point normalIndex sideIndex step)
open MHD.PressureRows (label db SpatialJet)
open Cartesian (e)
open scoped ContDiff

/-- Only the row of this tuple enters the graph rate. The other
slots are unused in the graph identities. -/
def symbols (i : Family) : Normal.Symbols (Fin 2) (State × State) where
  R := 0
  Λ := 0
  M := 0
  D := 0
  ℓ := (fixedSelection i).e.ℓ.comp (ContinuousLinearMap.snd ℝ State State)

/-- Retain the physical state and the three spatial derivatives of Y. -/
def spatial (v : (State × State) × (PressureWord.Index → State × State)) :
    SpatialJet :=
  (v.1.1,(v.2 normalIndex).2,fun a => (v.2 (sideIndex a)).2)

theorem spatial_smooth : ContDiff ℝ ∞ spatial := by
  have hd (k : PressureWord.Index) :=
    (contDiff_apply ℝ (State × State) k).comp
      (contDiff_snd (𝕜 := ℝ) (E := State × State)
        (F := PressureWord.Index → State × State) (n := ∞))
  exact contDiff_fst.fst.prodMk ((hd normalIndex).snd.prodMk
    (contDiff_pi.mpr fun a => (hd (sideIndex a)).snd))

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
