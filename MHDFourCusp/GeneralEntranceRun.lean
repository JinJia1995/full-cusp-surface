import MHDFourCusp.GeneralEntranceBothFaces

/-!
# The remaining local continuation problem on an arbitrary tilted interval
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

open FullBoundary (Problem Development Greatest)
open PressureRows (db dy)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open General.Entry.Sample (Site spectralSet ScaleRoom)
variable {P : Problem 2 State} {u : Development P} {R ε δ : ℝ}

/-- A regular pressure chart on every prefix strictly before T. No
differentiability at the last slice is included. -/
structure Run (u : Development P) (B : Box) (q : Chart) (η Δ R : ℝ) (N : ℕ) where
  z : Angles
  d : ℝ
  hd : d ≤ R
  v : Slope
  hv : ‖v‖ ≤ d
  small : η*d ≤ 1/12
  width : 0 < Δ*η^2
  sub : Icc (entryBox width (le_refl 0)).lo (entryBox width (le_refl 0)).hi ⊆ Icc B.lo B.hi
  slow : Lapse B (lowerLapse (torusProfile z d v) η)
  c : ℝ
  φ : Point → ℝ
  T : ℝ
  pos : 0 < T
  cap : T ≤ 2*η^50
  matched : MatchesFace B q B (position q φ)
  germ : ∀ y ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start y)] q.Φ
  runs : ∀ s ∈ Ico 0 T, (atlas q u.dom u.sol c sub slow).Runs φ s

namespace Run
variable (w : Run u B q η Δ R N)

def cell := entryBox w.width (le_refl 0)

def chart := position q w.φ

def lapse := lowerLapse (torusProfile w.z w.d w.v) η

def clock := affineClock (Cartesian.time 2) (B.start • dt) w.lapse

def Regular (Y : ℝ) : Prop :=
  ∀ s (hs : s ∈ Ico 0 w.T), let b := entryBox w.width hs.1
    b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth w.chart (w.clock y)) ∧
    ∀ a ∈ Icc b.start b.stop, ∀ y ∈ Icc b.lo b.hi,
      b.weight y < 1 ∨ b.slope y ≠ 0 →
        ∀ β : Word, 0 < β.length → β.length ≤ N →
          ‖jet β (state w.chart ∘ w.clock) (event a y)‖ ≤ Y ∧
          ‖jet β (w.chart.Φ ∘ w.clock) (event a y)‖ ≤ Y

def Extends : Prop :=
  w.T ≤ (51/49)*η^50 → ∀ j > (0:ℝ),
    (∀ s ∈ Ico 0 w.T, j ≤ cutMinimum w.cell (w.chart.J ∘ w.clock) s) →
    (∃ E : ℝ, ∀ s ∈ Ico 0 w.T,
      PaidSlice w.cell.lo w.cell.hi (Cartesian.spatial 2) Cartesian.e none
        (state w.chart ∘ w.clock) (Recovery.Product.pulledPositionJet w.chart w.clock) N η E s) →
    (∀ s ∈ Ico 0 w.T, ∀ z : Cell w.cell, w.chart.J (w.clock (event s z)) ≤ 1 ∧
      ‖state w.chart (w.clock (event s z)) - state w.chart (event B.start z)‖ ≤ η^5) →
    ∃ τ > (0:ℝ), ∀ᶠ s in 𝓝[<] w.T, (atlas q u.dom u.sol w.c w.sub w.slow).Patch w.φ s (s+τ)

end Run

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
