import MHDFourCusp.GeneralEntranceRepresentative

/-!
# The pressure equation and the physical germ for the periodic representative
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entrySolution) "Σ₁" => Sample c i B J N k n

open FullBoundary (Development)
open PressureRows (Eigen)
open PressureWord (Smooth SameChartGerm)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r : ℝ} {s : Sample c i B J N k n}

theorem Attached.solves (h : s.Attached v) :
    ∀ᶠ y in 𝓝 s.physical, Divergence.SolvesAt s.V y ∧ Divergence.divB s.V y = 0 := by
  have pos : 0 < Cartesian.time 2 s.physical := s.actual.1
  rw [h.field]
  filter_upwards [v.nhds_of_pos (h.inside s.actual) pos,
    continuousAt_const.eventually_lt (Cartesian.time 2).continuous.continuousAt pos] with y hy ht
  have ok := (h.physical y hy).2 ht
  exact ⟨ok.2.1,ok.2.2.1⟩

theorem Attached.smooth (h : s.Attached v) (hk : 2 ≤ k)
    (w : Window i e u r) (hs : s.Both (radiusSet u r)) :
    Smooth (s.chart e) s.target := by
  have hu : ContDiffAt ℝ ∞ (s.chart e).u ((s.chart e).graph s.target) := by
    rw [s.graph_at hk w.row]
    exact s.smooth _ s.actual
  have gr := s.atlas_smooth hk
  obtain ⟨speed,reg,_⟩ := w.live _ hs.1
  refine ⟨⟨hu.of_le (by decide),?_,gr.of_le (by decide),s.thickness_pos hk,?_,
    reg.scale s.principal_ne⟩,hu,gr,speed,contDiffAt_const.smul (w.smooth _ hs.1)⟩
  · rw [s.graph_at hk w.row]
    exact h.solves.mono fun _ a => a.1
  · have inv := s.ready.inverse hk s.time s.label s.θ (s.chart e).e (s.signed w.row)
    have coord := inv.atPoint.coordinate
    rw [inv.right] at coord
    exact ⟨_,coord⟩

theorem Attached.full_at (h : s.Attached v) (hk : 2 ≤ k)
    (w : Window i e u r) (hs : s.Both (radiusSet u r)) :
    let f := s.full v e
    Smooth f s.target ∧ f.graph s.target ∈ v.dom ∧ f.u =ᶠ[𝓝 (f.graph s.target)] v.sol ∧
    PressureWord.state f =ᶠ[𝓝 s.target] PressureWord.state (s.chart e) := by
  intro f
  have sm := h.smooth hk w hs
  have same := h.germ hk w.row
  have eq : f.graph s.target = s.physical :=
    same.graph.eq_of_nhds.trans (s.graph_at hk w.row)
  refine ⟨same.smooth sm,eq.symm ▸ h.inside s.actual,?_,same.state sm⟩
  rw [eq]
  exact world_germ v (h.inside s.actual) s.actual.1

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.solves
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.smooth
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.full_at
