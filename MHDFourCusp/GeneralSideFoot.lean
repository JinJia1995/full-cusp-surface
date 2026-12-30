import MHDFourCusp.GeneralSideRegular
import MHDFourCusp.GeneralSideDisk

/-!
# Pressure inversion on a transversely unrestricted entrance
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Eigen Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)
open Fiber (uniformClockCost torusProfile torusProfile_smooth entranceClock_smooth entranceClock_zero
  torus_clock_jet_uniform torus_clock_jet_uniform_of_pos)
open General.Entry.Sample (Static FaceJets)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open LowerMatrix (normalized normalized_smooth)
open Cut (canonicalCut entryBox)
open scoped ContDiff

variable {B b : Box} {q f : Chart} {e : Eigen} {K : Set Q}
    {η D r A M H E Y ρ T L V B₀ G L₁ H₁ c Λ ν₀ Δ d : ℝ} {N j : ℕ}
    {cut : ℝ → ℝ} {v : Slope}

open FullBoundary (Development Greatest)
open PressureRows (db dy)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open General.Entry.Sample (Site spectralSet ScaleRoom)
open Cut (HighField)
open Fiber (HighPencil Trial fieldBudget)
variable {R ε δ : ℝ} {i : Family} {S : Set State} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem S g)} {c₀ : General.PlaneBounds} {B₁ J₁ : ℝ}
    {s : Site c₀ i B₁ J₁ R} {m : ℕ}
open Fiber (atLabel)
open Fiber.CollarInverse (chart_foot_data incoming_lift fundamental_shift label_translate shift_graph)
open General (background fields)
open General.Entry.Sample (reserve)
open MHDFourCusp.Terminal.EntranceCell.Compression (physical_prefix_representation)
variable {β : ℝ}

theorem face_period (h : s.Front u B q δ ε η A N) (j : Axis) :
    Function.Periodic q.Φ ((2*Real.pi) • dy j) := by
  have per : B.shift j = (2*Real.pi) • dy j := by
    rw [Box.shift,h.actual.rate.right,h.actual.rate.left,
      CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
    rfl
  rw [← per]
  obtain ⟨_,ok,_⟩ := h.physical
  exact ok.coordinate j

theorem entry_foot (h : s.Front u B q δ ε η A N) (hu : Greatest u) (hA : 0 ≤ A)
    (close : ∀ z ∈ Icc B.lo B.hi, dist (q.U (event B.start z)) (background β) ≤ D*η) :
    Collar.FaceData q B.start δ (reserve B₁ J₁) (4^N*A) D η β N ∧
      Collar.Incoming q B.start δ u.dom := by
  have core (z : Space) (hz : |z 0| < δ) (ang : ∀ j : Axis, z j.succ ∈ Icc 0 (2*Real.pi)) :
      z ∈ Icc B.lo B.hi := by
    rw [h.actual.rate.left,h.actual.rate.right]
    exact CartesianEnergy.mem_cell.mpr ⟨hz.le,ang⟩
  have per := face_period h
  obtain ⟨sm,field⟩ := face_reg h
  have start := left_mem_Icc.mpr B.time
  have data := chart_foot_data (q := q) (s := B.start) (R := δ)
    (c := reserve B₁ J₁) (N := N) (B := D*η+‖background β-MHD.rest‖) (ε := 1) hA per field
    (fun z hz ang => by
      have mem := core z hz ang
      have est := h.high.ordinary z mem
      refine ⟨sm _ start z mem,h.actual.trace.floor z mem,?_,est.packed,est.position⟩
      rw [mul_one]
      apply (norm_sub_le_norm_sub_add_norm_sub _ (background β) _).trans
      rw [← dist_eq_norm]
      exact add_le_add (close z mem) le_rfl)
  refine ⟨⟨data.smooth,data.floor,data.position,data.regular,data.value,?_,data.physical⟩,?_⟩
  · intro z hz
    obtain ⟨v,hv,cell,move⟩ := fundamental_shift z
    have val := close (z+v) (core _ (by simpa only [Pi.add_apply,hv,add_zero]) cell)
    change dist (q.U (atLabel B.start (z+v))) (background β) ≤ _ at val
    rw [dist_eq_norm,PressureRows.Chart.U,label_translate,shift_graph (move q.Φ per) hv,
      move q.u field (q.graph (atLabel B.start z))] at val
    exact val
  · exact incoming_lift per field (fun j p => u.periodic j p) (fun z hz ang =>
      ⟨(physical_prefix_representation h.physical hu h.positive start (core z hz ang)).1,
        sm _ start z (core z hz ang)⟩)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.face_period
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.entry_foot
