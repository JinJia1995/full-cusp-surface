import MHDFourCusp.GeneralEntranceGeometry
import MHDFourCusp.GeneralFlowTrace
import MHDFourCusp.ClockVariationTube

/-!
# From the pressure samples to a closed entrance face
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
local notation (name := entryFace) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen)
open MHDFourCusp.Terminal.ClockVariation (box space_event)
open PressureEnergy (Box Space)
open CartesianEnergy (cell mem_cell)
open PressureWord.Top (level μ)
variable {δ : ℝ}

def face (s : Σ₁) (hd : 0 < δ) := box s.ε s.t hd

theorem face_mem (s : Σ₁) (hd : 0 < δ) {z : Space} (hz : z ∈ Icc (s.face hd).lo (s.face hd).hi) :
    |z 0| ≤ δ := (mem_cell.mp hz).1

theorem zero_mem (s : Σ₁) (hd : 0 < δ) : (0 : Space) ∈ Icc (s.face hd).lo (s.face hd).hi :=
  mem_cell.mpr ⟨by simpa using hd.le,fun _ => ⟨le_rfl,by change 0 ≤ 2*Real.pi; positivity⟩⟩

def onFace (s : Σ₁) (hd : 0 < δ) (hr : δ < s.ρ/2) (z : Space)
    (hz : z ∈ Icc (s.face hd).lo (s.face hd).hi) : Σ₁ :=
  {s with u := s.t-s.ε^50, time := s.ready.entry, l := z 0,
          label := (s.face_mem hd hz).trans_lt hr, θ := fun j => z j.succ}

theorem face_target (s : Σ₁) (hd : 0 < δ) (hr : δ < s.ρ/2)
    (z : Space) (hz : z ∈ Icc (s.face hd).lo (s.face hd).hi) :
    PressureEnergy.event (s.face hd).start z = (s.onFace hd hr z hz).target :=
  space_event _ _

theorem face_short (s : Σ₁) : s.t - (s.t-s.ε^50) ≤ s.ε := by
  rw [sub_sub_cancel]
  exact pow_le_of_le_one s.pos.le s.unit (by decide)

theorem face_positive (s : Σ₁) (hd : 0 < δ) : 0 < (s.face hd).start := by
  have h := s.ready.inlet
  have ht : s.t-s.ε^50 ∈ Ico (s.t-s.w) s.t :=
    ⟨(sub_lt_sub_left h.band.reach _).le,sub_lt_self _ (pow_pos s.pos 50)⟩
  exact (h.band.strip _ ht s.a (by simpa using (pow_pos s.pos 50).le.trans h.band.reach.le)).1

theorem min_le {q : PressureRows.Chart} {b : Box}
    (h : ∀ z ∈ Icc b.lo b.hi, 0 < q.J (PressureEnergy.event b.start z))
    {z : Space} (hz : z ∈ Icc b.lo b.hi) :
    μ b q b.start ≤ q.J (PressureEnergy.event b.start z) := by
  have h₀ : BddBelow (range (level b q b.start)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,rfl⟩
    exact (h v v.property).le
  exact csInf_le h₀ (mem_range_self (f := level b q b.start) ⟨z,hz⟩)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.face_mem
#print axioms MHDFourCusp.MHD.General.Entry.Sample.zero_mem
#print axioms MHDFourCusp.MHD.General.Entry.Sample.face_target
#print axioms MHDFourCusp.MHD.General.Entry.Sample.face_short
#print axioms MHDFourCusp.MHD.General.Entry.Sample.face_positive
#print axioms MHDFourCusp.MHD.General.Entry.Sample.min_le
