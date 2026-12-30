import MHDFourCusp.GeneralEntranceRunInputs

/-!
# Passing all the way from the maximal chart to a physical trial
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

theorem Run.recorded {J₀ : ℝ} (h : s.Front u B q δ ε η A N)
    (w : Run u B q η Δ R N) (he : ε ∈ Ioc 0 1) (small : s.p.C*ε ≤ i.k/50)
    (hΔ : 0 < Δ) (hd : w.d ≤ G)
    (α : Cell w.cell → ℝ) (hr : ∀ y : Cell w.cell, w.lapse (event 0 y) = α y)
    (t : Trial u q B.start i η α (fieldBudget s.hκ δ Δ E s.p.budget J₀ hΔ s.p.budget_nonneg))
    (tq : t.q = w.chart) (tF : t.F = w.clock) (tT : t.T = w.T) (tn : t.N = N)
    (paid : ∀ l ∈ Ico 0 w.T, PaidSlice w.cell.lo w.cell.hi (Cartesian.spatial 2) Cartesian.e none
      (state w.chart ∘ w.clock) (Recovery.Product.pulledPositionJet w.chart w.clock) N η E l)
    (per : ∀ j : Axis, Function.Periodic w.φ ((2*Real.pi) • dy j))
    (high : HighField w.cell.lo w.cell.hi w.chart w.clock η w.T m H)
    {F : Cell w.cell → ℝ}
    (last : LastSpacing i η 0 w.T (cutLevel w.cell (w.chart.J ∘ w.clock))
      (cutMinimum w.cell (w.chart.J ∘ w.clock)) F) :
    Recorded u B w.cell q i ε α (s.p.paid i s.hκ δ hΔ E G) N m H := by
  obtain ⟨f,row,reg⟩ := h.physical_row he.1
  have hq : t.q.e = f.scaled ε := by rw [tq]; exact row
  have face := h.actual.transfer w.matched w.germ
  refine record (κ := General.Entry.Sample.reserve B₁ J₁) (δ := δ) (a := s.a)
    (G₀ := F) (z := w.z) t tF hr he h.range s.room w.small w.hv hd small w.sub
    (cell_center w.width) s.p.initial reg hq ?_ ?_ ?_ tn ?_ ?_
  · rw [tq]
    exact face
  · rw [tq,tF,tT,tn]
    exact paid
  · rw [tq,tF,tT]
    exact last
  · rw [tq,tF,tT]
    exact high
  · rw [tq]
    exact per

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Run.recorded
