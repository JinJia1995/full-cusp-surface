import MHDFourCusp.GeneralEntranceAtZero

/-!
# The physical trial for every admissible clock and the same terminal time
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

theorem actual_trial (t : Trial u q B.start i η α w)
    (ht : t.F = affineClock (Cartesian.time 2) (B.start • dt)
      (lowerLapse (torusProfile z d v) η))
    (hr : ∀ y : Cell b, lowerLapse (torusProfile z d v) η (event 0 y) = α y)
    (he : ε ∈ Ioc 0 1) (hη : η ∈ Icc ε (2*ε))
    (hs : η*d ≤ 1/12) (hv : ‖v‖ ≤ d) (hd : d ≤ G) (small : p.C*ε ≤ i.k/50)
    (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (hz : (0:Space) ∈ Icc b.lo b.hi)
    (hL : uniformClockCost 13 p.L ≤ w.B₀)
    (reg : NormalRows.Region (symbols e) (spectralSet U r p.R) K)
    (row : t.q.e = e.scaled ε)
    (face : Initial p i U B t.q κ δ ε ε r a)
    (paid : ∀ s ∈ Ico 0 t.T, PaidSlice b.lo b.hi (Cartesian.spatial 2) Cartesian.e none
      (state t.q ∘ t.F) (pulledPositionJet t.q t.F) t.N η w.E s)
    (last : LastSpacing i η 0 t.T (cutLevel b (t.q.J ∘ t.F))
      (cutMinimum b (t.q.J ∘ t.F)) G₀) :
    ∃ t' : Trial u q B.start i ε α {w with J₀ := charge i p.K (6*G)},
      t'.q = t.q ∧ t'.F = t.F ∧ t'.T = t.T ∧ t'.N = t.N ∧ t'.S = t.S := by
  have pos := he.1.trans_le hη.1
  have height := (accurate_window he.1 small face.accurate).2
  refine t.restore he.1 hη.1 reg row (entry_low t sub hz height) ?_ ?_
    (physical_jets t ht pos.le hs hv sub face.fields.initial hL) ?_ last
  · intro y
    rw [show atLabel 0 y = event 0 y by rfl,entry_first t y,← hr y]
    exact true_rate he hη ((Fiber.torusProfile_bound z hv (event 0 y)).trans
      (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 6)))
      (face.rate.derivative y (sub y.property))
  · intro y
    rw [show atLabel 0 y = event 0 y by rfl,entry_zero t y]
    exact (face.fields.static y (sub y.property)).region
  · intro s hx
    refine paid_smaller (b := b) (q := t.q) (F := t.F) he.1.le hη.1 ?_
      (fun y => (t.data s hx y).1) (paid s hx)
    intro y
    rw [ht,affine_entrance]
    exact (entranceClock_smooth _ _ (torusProfile_smooth z d v)).contDiffAt

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.actual_trial
