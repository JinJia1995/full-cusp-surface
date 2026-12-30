import MHDFourCusp.HighGraph
import MHDFourCusp.HighAffinePhysical

/-!
# Reading the weighted jet in physical coordinates

Along a spatial axis the dilation contributes r. The signal was
multiplied by j/(r ε), so its derivative is precisely the old
derivative weighted by j/ε. This holds locally with j frozen at
the center, even when the original reference spacing varies.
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

open MHD.PressureRows (weighted jetAt)

theorem spatial_augmented {z h : Point} {r j ε : ℝ} {U : Point → State}
    (hr : 0 < r) (hU : DifferentiableAt ℝ U (z+r • h)) :
    spatial (physicalJet e (augmented z r j ε U) h) =
      weighted (j/ε) (jetAt U (z+r • h)) := by
  have hp : DifferentiableAt ℝ (physical z r U) h :=
    hU.comp h (((hasFDerivAt_id (𝕜 := ℝ) h).const_smul r).const_add z).differentiableAt
  have hs : DifferentiableAt ℝ (signal z r j ε U) h :=
    (hp.sub_const _).const_smul _
  have he (k : PressureWord.Index) :
      (step k (augmented z r j ε U) h).2 = (j/ε) • step k U (z+r • h) := by
    rw [← signal_step hr hU]
    exact congrArg Prod.snd (DFunLike.congr_fun
      (hp.hasFDerivAt.prodMk hs.hasFDerivAt).fderiv (e k))
  exact Prod.ext rfl (Prod.ext (he normalIndex) (funext fun a => he (sideIndex a)))

variable {i : Family} {ρ L B : ℝ} (c : Sample i ρ L B)

theorem radius_pos : 0 < radius c.ε := pow_pos c.pos _

private theorem spatial_anchor {U : Point → State} (hu : ContDiffAt ℝ ∞ U c.z) :
    spatial (physicalJet e (augmented c.z (radius c.ε) (c.J c.p) c.ε U) 0) =
      c.anchor U c.p := by
  have hd : DifferentiableAt ℝ U (c.z + radius c.ε • (0:Point)) := by
    rw [smul_zero,add_zero]
    exact hu.differentiableAt (by simp)
  rw [spatial_augmented (radius_pos c) hd,smul_zero,add_zero,Sample.anchor,c.G_point]

theorem spatial_actual :
    spatial (physicalJet e (actual c) 0) = c.anchor c.u.sol c.p :=
  spatial_anchor c c.close.smooth

theorem spatial_plane :
    spatial (physicalJet e (plane c) 0) = c.anchor c.d.sol c.p :=
  spatial_anchor c c.plane.1

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
