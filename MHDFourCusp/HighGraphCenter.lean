import MHDFourCusp.HighGraphData
import MHDFourCusp.HighGraphSpatial
import MHDFourCusp.HighGraphRate
import MHDFourCusp.HighAffineGraph

/-!
# Centering the label and the physical jet

Let G denote the original graph and g its dilate. The identity
z + r g(h) = G(rescale(h)) lets us differentiate in the new units
and then return to the original chart without introducing another
inverse. The factor j is fixed at the reference center throughout.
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

variable {i : Family} {ε r j : ℝ} {p z : Point}
  {U : Point → State} {Φ : Point → ℝ} {V : Point → Q}

theorem rescale_label (p h : Point) (r j : ℝ) :
    label (rescale p r j h) - label p = (r/j)*label h := by
  simp only [rescale,map_add,map_smul,PressureRows.label_b,smul_eq_mul]
  ring

theorem center_tendsto (p : Point) (r j : ℝ) :
    Tendsto (rescale p r j) (𝓝 0) (𝓝 p) := by
  simpa only [rescale_zero] using (rescale_smooth p r j).continuous.tendsto 0

theorem centered_zero (p : Point) (r j : ℝ) (Φ : Point → ℝ) :
    graphMap e normalIndex label (height p r j Φ) 0 = 0 := by
  simp [graphMap]

namespace GraphData
variable (g : GraphData i ε p z U Φ V)
include g

theorem physical_graph (hr : 0 < r) (j : ℝ) (h : Point) :
    z + r • graphMap e normalIndex label (height p r j Φ) h =
      graphMap e normalIndex label Φ (rescale p r j h) := by
  rw [← g.center]
  simp only [graphMap,height,show e normalIndex = db from rfl]
  rw [smul_add,smul_smul,mul_sub,mul_inv_cancel_left₀ hr.ne']
  simp only [rescale,map_add,map_smul,PressureRows.label_b,smul_eq_mul]
  module

theorem centered_label (hr : 0 < r) (hj : 0 < j) :
    ∀ᶠ h in 𝓝 (0:Point), (symbols i).ℓ
      (augmented z r j ε U (graphMap e normalIndex label (height p r j Φ) h)) = label h := by
  filter_upwards [(center_tendsto p r j).eventually g.levels] with h hh
  have hm : ε⁻¹ * ((fixedSelection i).e.ℓ (U (graphMap e normalIndex label Φ
      (rescale p r j h))) - (fixedSelection i).e.ℓ (U z)) = (r/j)*label h := by
    rw [mul_sub,← rescale_label p]
    exact hh
  change (fixedSelection i).e.ℓ ((j/(r*ε)) •
    (U (z+r • graphMap e normalIndex label (height p r j Φ) h) - U z)) = _
  rw [g.physical_graph hr,map_smul,map_sub,smul_eq_mul,div_mul_eq_div_div,
    div_eq_mul_inv (j/r),mul_assoc,hm]
  field_simp
  ring

theorem rate (hr : 0 < r) (hj : 0 < j) (k : PressureWord.Index) :
    step k (height p r j Φ) =ᶠ[𝓝 0] phiRate normalIndex label e (symbols i) k ∘
      (physicalJet e (augmented z r j ε U) ∘ graphMap e normalIndex label (height p r j Φ)) :=
  graph_rate (height_smooth g.graph r j) (augmented_smooth g.field r j ε)
    (centered_zero p r j Φ) (g.centered_label hr hj) k

theorem centered_read (he : 0 < ε) (hr : 0 < r) (hj : 0 < j) :
    readJet i ∘ spatial ∘ (physicalJet e (augmented z r j ε U) ∘
      graphMap e normalIndex label (height p r j Φ)) =ᶠ[𝓝 0]
    convert ε j ∘ V ∘ rescale p r j := by
  have ht : Tendsto (graphMap e normalIndex label Φ) (𝓝 p) (𝓝 z) := by
    have h := (graphMap_deriv e normalIndex label (g.graph.differentiableAt
      (by simp))).continuousAt.tendsto
    rw [g.center] at h
    exact h
  have ha := center_tendsto p r j
  filter_upwards [ha.eventually g.read,ha.eventually (ht.eventually (Entry.diff_near g.field))]
    with h hread hd
  rw [← g.physical_graph hr] at hd
  simp only [Function.comp_apply]
  rw [spatial_augmented hr hd,read_at i he hj,g.physical_graph hr,hread]

end GraphData
end MHDFourCusp.Terminal.EntranceCell.Dilation
end
