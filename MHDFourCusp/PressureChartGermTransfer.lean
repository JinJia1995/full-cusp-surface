import MHDFourCusp.EntranceCellPeriodic
import MHDFourCusp.PressureSmoothPacked

/-! Both the pressure state and the strip regularity depend only on the
germs of the graph and physical field. In particular we may use one
periodic representative of the greatest field on all prefixes. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set Filter Topology
open PressureRows (Chart D)
open scoped ContDiff Topology

structure SameChartGerm (g g' : Chart) (z : Point) : Prop where
  branch : g'.e = g.e
  position : g'.Φ =ᶠ[𝓝 z] g.Φ
  field : g'.u =ᶠ[𝓝 (g.graph z)] g.u

namespace SameChartGerm
variable {g g' : Chart} {z : Point} (h : SameChartGerm g g' z)
include h

theorem graph : g'.graph =ᶠ[𝓝 z] g.graph := by
  filter_upwards [h.position] with w hw
  simp only [Chart.graph,hw]

theorem value (hs : Smooth g z) : g'.U =ᶠ[𝓝 z] g.U := by
  filter_upwards [h.graph,h.field.comp_tendsto hs.valid.graph_smooth.continuousAt.tendsto]
    with w hw hu
  change g'.u (g.graph w) = g.u (g.graph w) at hu
  simpa only [Chart.U,hw] using hu

theorem state (hs : Smooth g z) : PressureWord.state g' =ᶠ[𝓝 z] PressureWord.state g := by
  filter_upwards [h.position.eventuallyEq_nhds,(h.value hs).eventuallyEq_nhds] with w hw hu
  simp only [PressureWord.state,pack,Chart.data,Chart.V,Chart.J,Chart.K,Chart.W,Chart.args,
    D,hw.fderiv_eq (𝕜 := ℝ),hu.fderiv_eq (𝕜 := ℝ),hu.eq_of_nhds,h.branch]

theorem smooth (hs : Smooth g z) : Smooth g' z := by
  have hJ : g'.J z = g.J z :=
    congrArg (fun q : Q => q.2.1.1) (h.state hs).eq_of_nhds
  have hA : g'.args z = g.args z :=
    congrArg (fun q : Q => (q.1,q.2.1.2)) (h.state hs).eq_of_nhds
  have hSol : ContDiffAt ℝ ∞ g'.u (g'.graph z) := by
    rw [h.graph.eq_of_nhds]
    exact hs.physical.congr_of_eventuallyEq h.field
  refine ⟨⟨hSol.of_le (by decide),?_,(hs.graph.congr_of_eventuallyEq h.position).of_le (by decide),
    hJ.symm ▸ hs.valid.positive,?_,?_⟩,hSol,hs.graph.congr_of_eventuallyEq h.position,?_,?_⟩
  · rw [h.graph.eq_of_nhds]
    exact Terminal.EntranceCell.solves_germ h.field hs.valid.physical
  · obtain ⟨a,ha⟩ := hs.valid.coordinate
    refine ⟨a,?_⟩
    filter_upwards [ha,h.value hs] with w hw hv
    rwa [h.branch,hv]
  · rw [h.branch,hA]; exact hs.valid.eigen
  · rw [h.branch,hA]; exact hs.speed
  · rw [h.branch,hA]; exact hs.vector

end SameChartGerm
end MHDFourCusp.MHD.PressureWord
end
#print axioms MHDFourCusp.MHD.PressureWord.SameChartGerm.smooth
