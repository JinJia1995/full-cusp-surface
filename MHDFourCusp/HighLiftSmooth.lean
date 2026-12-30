import MHDFourCusp.HighLiftCenters
import MHDFourCusp.HighAffineGraph

/-!
# Smoothness of the centered heights on neighborhoods

The local graph comparison uses a smooth representative of each
germ. We get smoothness on a neighborhood of the actual center
from the inverse at every nearby pressure level. On the reference
side we use the interior of the outgoing plane rectangle.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Topology Set FullAtlas
open MHD Regional
open MHD.PressureWord (Point)
open MHD.PressureRows (label)
open scoped ContDiff

variable {i : Family} {ρ L B : ℝ}

private theorem height_local {p : Point} {Φ : Point → ℝ}
    (hΦ : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ Φ x) (r j : ℝ) :
    ∀ᶠ x in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (height p r j Φ) x := by
  have ht : Tendsto (rescale p r j) (𝓝 0) (𝓝 p) := by
    simpa only [rescale_zero] using (rescale_smooth p r j).continuous.tendsto 0
  filter_upwards [ht.eventually hΦ] with x hx
  exact contDiffAt_const.mul
    ((hx.comp x (rescale_smooth p r j).contDiffAt).sub contDiffAt_const)

theorem actualHeight_smooth (c : Sample i ρ L B) :
    ∀ᶠ x in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (actualHeight c) x := by
  apply height_local
  have ht : ∀ᶠ p in 𝓝 c.target, Cartesian.time 2 p ∈ interior (Times c.ε c.τ i) :=
    (Cartesian.time 2).continuous.continuousAt.eventually
      (isOpen_interior.mem_nhds (by rw [Sample.target,time_event]; exact c.hs))
  have hb : ∀ᶠ p in 𝓝 c.target, |label p| < ρ/2 :=
    label.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by rw [Sample.target,label,long_event]; exact c.hl)
  filter_upwards [ht,hb] with p hp hq
  have he : ContDiffAt ℝ ∞ c.f.Φ
      (event (Cartesian.time 2 p) (label p) (FullAtlas.transverse p)) :=
    (c.g.at_level hp hq (FullAtlas.transverse p)).2.2.1.congr_of_eventuallyEq
      (position_germ c.u c.w hp hq (FullAtlas.transverse p))
  rwa [label,event_coordinates] at he

theorem planeHeight_smooth (c : Sample i ρ L B) :
    ∀ᶠ x in 𝓝 (0 : Point), ContDiffAt ℝ ∞ (planeHeight c) x := by
  apply height_local
  have ht : Tendsto planeProj (𝓝 c.p) (𝓝 c.v) := by
    rw [← c.proj]
    exact planeProj.continuous.continuousAt
  filter_upwards [ht.eventually (eventually_mem_set.mpr (interior_mem_nhds.mpr c.inside))]
    with p hp
  have hs := mem_interior_iff_mem_nhds.mp hp
  exact ((c.w.smooth_Φ _ (interior_subset hp)).contDiffAt hs).comp p
    planeProj.contDiff.contDiffAt

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
