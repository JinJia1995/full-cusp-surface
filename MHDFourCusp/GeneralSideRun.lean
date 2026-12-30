import MHDFourCusp.GeneralSideFront
import MHDFourCusp.TiltedCollarRegular
import MHDFourCusp.TiltedJointReachEntry
import MHDFourCusp.TiltedJointEntryMatch

/-!
# Regularity of every reached section and the required lateral disks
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
open MHDFourCusp.Terminal.EntranceCell (change_position_open active_away collarBudget collarBudget_nonneg)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (sectionPoint_eq Represents sectionPoint)
open Fiber (atLabel entranceClock entranceClock_zero)
open Cut (entryBox_cutoff)
open CartesianEnergy (mem_cell)

def Disks (u : Development (Cauchy.problem S g)) (B : Box) (q : Chart) (η Δ D : ℝ) (N : ℕ) : Prop :=
  ∀ y ∈ CartesianEnergy.cell (Δ*η^2), Δ*η^2/4 ≤ |y 0| →
    Collar.Interior u q.u B.start (η^8/4) (6*η^50) η D (2*N+1) (Collar.foot q B.start y)

theorem Run.periodic (h : s.Front u B q δ ε η A m) (w : Run u B q η Δ R N)
    (j : Axis) : Function.Periodic w.chart.Φ ((2*Real.pi) • dy j) := by
  have shift : B.shift j = (2*Real.pi) • dy j := by
    rw [Box.shift,h.actual.rate.right,h.actual.rate.left,CartesianEnergy.top_y,
      CartesianEnergy.bottom_y,sub_zero]
    rfl
  rw [← shift]
  exact (w.runs 0 ⟨le_rfl,w.pos⟩).periodic j

theorem Run.traced (w : Run u B q η Δ R N) (a : ℝ) (ha : a ∈ Ico 0 w.T)
    (y : Space) (hy : y ∈ CartesianEnergy.cell (Δ*η^2)) :
    Smooth w.chart (entranceClock B.start η (torusProfile w.z w.d w.v) (atLabel a y)) := by
  have rep : Represents u.dom u.sol w.chart w.c (sectionPoint B w.lapse a y) :=
    (w.runs a ha).valid a ⟨ha.1,le_rfl⟩ ⟨y,hy⟩
  unfold Run.lapse at rep
  rw [sectionPoint_eq w.slow,affine_entrance] at rep
  exact rep.smooth

theorem Run.clock_eq (w : Run u B q η Δ R N) :
    w.clock = entranceClock B.start η (torusProfile w.z w.d w.v) :=
  affine_entrance _ _ _

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Run.periodic
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Run.traced
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Run.clock_eq
