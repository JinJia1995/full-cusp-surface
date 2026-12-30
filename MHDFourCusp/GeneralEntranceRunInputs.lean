import MHDFourCusp.GeneralEntranceRun

/-!
# The energy inputs on each actual tilted history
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

theorem Run.inputs (h : s.Front u B q δ ε η A N) (w : Run u B q η Δ R N)
    (he : η ∈ Ioc 0 1) (hN : 23 ≤ N)
    (plan : LowerMatrix.Plan G L₁ H₁ c Λ ν₀ Δ)
    (prof : LowerMatrix.Profile cut (Δ*η^2))
    (test : StripNorm.UniformTest (symbols (s.e.scaled s.d)) Top.form (spectralSet s.u s.r s.p.R) M H)
    (fee : initialCost N M H (uniformClockCost N A) Δ * η^2 ≤ 1)
    (reg : w.Regular Y) :
    let k := canonicalCut w.chart B (Cartesian.time 2) (torusProfile w.z w.d w.v) cut N ν₀ η
    k.FieldInputs B w.width w.pos (spectralSet s.u s.r s.p.R)
      η s.a s.p.D s.p.two 1 s.p.budget 1 Y := by
  have strong := (h.energy.fields_high h.high).transfer w.matched w.germ
  exact strong.inputs w.z he w.small w.hv hN h.row plan prof test fee s.p.initial
    w.width w.pos w.sub reg

theorem cell_center {l : ℝ} (hl : 0 < l) :
    (0:Space) ∈ Icc (entryBox hl (le_refl 0)).lo (entryBox hl (le_refl 0)).hi := by
  apply CartesianEnergy.mem_cell.mpr
  exact ⟨by simpa using hl.le,fun j => ⟨le_rfl,by simp; positivity⟩⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Run.inputs
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.cell_center
