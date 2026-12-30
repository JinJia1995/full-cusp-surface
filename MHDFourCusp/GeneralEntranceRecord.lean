import MHDFourCusp.GeneralEntrancePencil

/-!
# Preserving the selected order and terminal derivative bounds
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

open General.Entry.Sample (Prices Initial AccurateFace ScaleRoom Lens spectralSet)
open FullBoundary (Development Problem)
open Fiber (Trial Budget atLabel entry_rate_eq)
open MaterialShrink (normalUnits)
open Recovery.Product (pulledPositionJet)
variable {ε τ κ δ a : ℝ} {i : Family} {P : Problem 2 State}
    {u : Development P} {w : Budget} {α : Cell b → ℝ} {G₀ : Cell b → ℝ}
    {p : Prices} {U : State} {z : Angles}
open PressureRows (dy)
open Cut (HighField)
variable {m : ℕ} {G' : ℝ}

theorem record (t : Trial u q B.start i η α w)
    (ht : t.F = affineClock (Cartesian.time 2) (B.start • dt)
      (lowerLapse (torusProfile z d v) η))
    (hr : ∀ y : Cell b, lowerLapse (torusProfile z d v) η (event 0 y) = α y)
    (he : ε ∈ Ioc 0 1) (hη : η ∈ Icc ε (τ*ε)) (room : ScaleRoom i G' τ)
    (hs : η*d ≤ 1/12) (hv : ‖v‖ ≤ d) (hd : d ≤ G) (small : p.C*ε ≤ i.k/50)
    (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hz : (0:Space) ∈ Icc b.lo b.hi)
    (hL : uniformClockCost 13 p.L ≤ w.B₀)
    (reg : NormalRows.Region (symbols e) (spectralSet U r p.R) K)
    (row : t.q.e = e.scaled ε)
    (face : Initial p i U B t.q κ δ ε ε r a)
    (paid : ∀ s ∈ Ico 0 t.T, PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none
      (state t.q ∘ t.F) (pulledPositionJet t.q t.F) t.N η w.E s)
    (last : LastSpacing i η 0 t.T (cutLevel b (t.q.J ∘ t.F))
      (cutMinimum b (t.q.J ∘ t.F)) G₀)
    (order : t.N = N) (high : HighField b.lo b.hi t.q t.F η t.T m H)
    (per : ∀ j : Axis, Function.Periodic t.q.Φ ((2*Real.pi) • dy j)) :
    Recorded u B b q i ε α {w with J₀ := charge i p.K (6*G)} N m H := by
  have size : η ∈ Icc ε (2*ε) := ⟨hη.1,hη.2.trans (mul_le_mul_of_nonneg_right room.bound he.1.le)⟩
  have lower := (accurate_window he.1 small face.accurate).1
  have time := enough_time he.1 hη room t.pos last (by
    intro y
    change _ ≤ t.q.J (t.F (event 0 y))
    rw [entry_zero t y]
    exact lower y (sub y.property))
  obtain ⟨t',tq,tF,tT,tn,_⟩ := actual_trial t ht hr he size hs hv hd small sub hz hL
    reg row face paid last
  refine ⟨t',tn.trans order,?_,?_⟩
  · rw [tq,tF,tT]
    exact fun _ => high time
  · rw [tq]
    exact per

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.record
