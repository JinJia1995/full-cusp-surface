import MHDFourCusp.HighGraphCenter

/-!
# The graph rates and readings used in entrance transfer

Both centered graphs pass through zero and use the same fixed row.
The recovered variables on each graph use the spacing of the
reference at the original center. In particular the scale factor
is held fixed in every derivative of these equalities.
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
open MHD.PressureWord (state Q pack)
open MHD.PressureRows (jetAt atJet forward)
open Regional (planeProj)

variable {i : Family} {ρ L B : ℝ} (c : Sample i ρ L B)

theorem actualHeight_center : ContDiffAt ℝ ∞ (actualHeight c) 0 :=
  height_smooth (actual_data c).graph _ _

theorem planeHeight_center : ContDiffAt ℝ ∞ (planeHeight c) 0 :=
  height_smooth (plane_data c).graph _ _

theorem actual_zero : graphMap e normalIndex label (actualHeight c) 0 = 0 :=
  centered_zero _ _ _ _

theorem plane_zero : graphMap e normalIndex label (planeHeight c) 0 = 0 :=
  centered_zero _ _ _ _

theorem actual_rate (k : PressureWord.Index) :
    step k (actualHeight c) =ᶠ[𝓝 0] phiRate normalIndex label e (symbols i) k ∘
      (physicalJet e (actual c) ∘ graphMap e normalIndex label (actualHeight c)) :=
  (actual_data c).rate (radius_pos c) c.J_pos k

theorem plane_rate (k : PressureWord.Index) :
    step k (planeHeight c) =ᶠ[𝓝 0] phiRate normalIndex label e (symbols i) k ∘
      (physicalJet e (plane c) ∘ graphMap e normalIndex label (planeHeight c)) :=
  (plane_data c).rate (radius_pos c) c.J_pos k

theorem actual_read :
    readJet i ∘ spatial ∘ (physicalJet e (actual c) ∘
      graphMap e normalIndex label (actualHeight c)) =ᶠ[𝓝 0]
    convert c.ε (c.J c.p) ∘ state c.f ∘ rescale c.target (radius c.ε) (c.J c.p) :=
  (actual_data c).centered_read c.pos (radius_pos c) c.J_pos

theorem plane_read :
    readJet i ∘ spatial ∘ (physicalJet e (plane c) ∘
      graphMap e normalIndex label (planeHeight c)) =ᶠ[𝓝 0]
    convert c.ε (c.J c.p) ∘ (planeState c.w ∘ planeProj) ∘
      rescale c.p (radius c.ε) (c.J c.p) :=
  (plane_data c).centered_read c.pos (radius_pos c) c.J_pos

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
