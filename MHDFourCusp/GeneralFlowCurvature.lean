import MHDFourCusp.GeneralFlowTrace
import MHDFourCusp.TiltedJointMaximalCusp

/-!
# Transfer of the physical spacing and curvature to the new chart
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event Space)
open PressureRows (Axis dy db D HasD)
open Divergence (dt)
open MHDFourCusp.Terminal (lower)
open MHDFourCusp.Terminal.EntranceCell (PressureTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open scoped ContDiff

variable {k : Cut} {B : Box} {i : Family} {δ d T ε K R A : ℝ}

variable {κ : ℝ}

open LowerMatrix (normalized Face)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)

theorem FieldTrace.transfer {b : Box} {f g : PressureRows.Chart}
    (h : FieldTrace κ i B f ε R A) (m : MatchesFace B f b g) : FieldTrace κ i b g ε R A := by
  have eq (z) (hz : z ∈ Icc B.lo B.hi) :
      g.J (PressureEnergy.event B.start z) = f.J (PressureEnergy.event B.start z) :=
    congrArg (fun v : Q => v.2.1.1) (m.state_germ z hz).eq_of_nhds
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [m.cell,m.time]
    intro z hz
    rw [(m.state_germ z hz).eq_of_nhds]
    exact h.state_bound z hz
  · rw [m.cell,m.time]
    intro z hz j
    have he : (normalized ε ∘ state g) =ᶠ[𝓝 (PressureEnergy.event B.start z)]
        (normalized ε ∘ state f) :=
      (m.state_germ z hz).fun_comp (normalized ε)
    rw [PressureWord.gradient,step,Chain.directional,he.fderiv_eq]
    exact h.derivative z hz j
  · unfold Face
    rw [m.cell,m.time]
    intro z hz
    rw [eq z hz]
    exact h.floor z hz
  rw [m.cell,m.time]
  obtain ⟨z,hz,hs⟩ := h.low
  exact ⟨z,hz,(eq z hz).le.trans hs⟩

/-- Restrict the original pressure face without reducing its floor
constant or its longitudinal curvature. -/
theorem field_entry_curvature (hr : 0 < δ) (hT : 0 ≤ T) (hw : δ ≤ d)
    (hb : k.t db = 0) (hy : ∀ j : Axis, k.t (dy j) = 0) (ho : k.d₀ = B.start • dt)
    (ready : ReadyFace i B k.q d ε K) (tr : FieldTrace κ i B k.q ε R A)
    (hg : ∀ z : Cell (entryBox hr hT), k.Germs (event 0 z))
    (curve : ∀ z ∈ Icc B.lo B.hi, ε^5 < Hierarchy.curvature k.q (event B.start z)) :
    (∀ z : Cell (entryBox hr hT), κ*(z.val 0)^2 ≤ k.q.J (k.F (event 0 z))) ∧
    ∀ z : Cell (entryBox hr hT), ε^5 < jet [some 0,some 0] (k.q.J ∘ k.F) (event 0 z) := by
  have sub : CartesianEnergy.cell δ ⊆ Icc B.lo B.hi := by
    rw [ready.left,ready.right]
    exact CartesianEnergy.cells hw
  exact canonical_entry_on_cell hr hT hb hy ho hg (fun z hz => tr.floor z (sub hz))
    (fun z hz => curve z (sub hz))

/-- The curvature comparison is local at the physical face. No estimate
of a positive-time derivative or lower bound in the core is involved. -/
theorem EntryData.fieldBend {k : Cut} {b B : Box} {i : Family} {ψ : Point → ℝ}
    {Δ ε K G R A : ℝ} (h : k.EntryData b B i ψ (Δ*ε^2) ε K G)
    (he : 0 < ε) (fee : (51/50)*i.k*ε^47 + 3*ε < κ*Δ^2) (hb : k.t db = 0)
    (hnormal : ∀ y (s : ℝ), ψ (y + s • db) = ψ y) (tr : FieldTrace κ i B k.q ε R A)
    (curve : ∀ z : Cell b, ε^5 < Hierarchy.curvature k.q (event B.start z))
    (osc : ∀ y z : Cell b, y.val 0 = z.val 0 →
      |k.q.J (event B.start y) - k.q.J (event B.start z)| ≤ ε^5) :
    k.EntryBend b ε := by
  obtain ⟨lo,hi⟩ := h.cell_sides
  refine EntryBend.of_osc he fee (by rw [lo,CartesianEnergy.bottom_zero])
    (by rw [hi,CartesianEnergy.top_zero]) ?_ ?_ ?_ ?_
  · intro z
    have germ := h.germs hnormal b.start (left_mem_Icc.mpr b.time) z z.property
    rw [germ.normal_curvature hb,h.entry_point z]
    exact curve z
  · intro z
    rw [h.entry_point z]
    exact tr.floor z (h.cell ▸ z.property)
  · obtain ⟨z,hz,hz'⟩ := tr.low
    let y : Cell b := ⟨z,h.cell.symm ▸ hz⟩
    refine ⟨y,?_⟩
    rw [h.entry_point y]
    exact hz'
  · intro y z eq
    rw [h.entry_point y,h.entry_point z]
    exact osc y z eq

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.FieldTrace.transfer
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.field_entry_curvature
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.EntryData.fieldBend
