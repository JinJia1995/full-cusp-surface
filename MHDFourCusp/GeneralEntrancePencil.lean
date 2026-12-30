import MHDFourCusp.GeneralEntranceRestore
import MHDFourCusp.TiltedMovingSoftSelection
import MHDFourCusp.TiltedJointMaximalSheet

/-!
# Flat and tilted clocks in the same physical coordinates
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
open Fiber (HighPencil torusProfile_flat offset torus_sheet_clock_of_slope torus_profile_slope_bound)
open PressureRows (dy)
open Cut (HighField)
variable {m : ℕ}

def Recorded (u : Development P) (B b : Box) (q : Chart) (i : Family) (ε : ℝ)
    (α : Cell b → ℝ) (w : Budget) (N m : ℕ) (H : ℝ) : Prop :=
  ∃ t : Trial u q B.start i ε α w,
    t.N = N ∧ HighField b.lo b.hi t.q t.F ε t.T m H ∧
      ∀ j : Axis, Function.Periodic t.q.Φ ((2*Real.pi) • dy j)

theorem on_pencil {l : ℝ} (hw : 0 < l) (he : 0 < ε) (hη : ε ≤ η)
    (hG : 0 ≤ G) (w : ℝ → Budget)
    (run : let b := entryBox hw (le_refl 0)
      ∀ z : Angles, ∀ D ≤ G, ∀ d ≤ D, ∀ v : Slope, ‖v‖ ≤ d →
      ∀ α : Cell b → ℝ, (∀ y : Cell b, lowerLapse (torusProfile z d v) η (event 0 y) = α y) →
        Icc b.lo b.hi ⊆ Icc B.lo B.hi ∧ Recorded u B b q i ε α (w D) N m H) :
    HighPencil u q B.start i ε G (w 0) (w G) B.lo B.hi N m H := by
  let b := entryBox hw (le_refl 0)
  obtain ⟨sub,flat⟩ := run 0 0 hG 0 le_rfl 0 (by simp) (fun _ => 1)
    (by intro y; simp [torusProfile_flat,lowerLapse])
  refine ⟨b.lo,b.hi,l,hw,sub,rfl,rfl,CartesianEnergy.bottom_y l,
    CartesianEnergy.top_y l,flat,?_⟩
  intro z p hp
  let d := ε*G/η
  have pos := he.trans_le hη
  have factor : η*d = ε*G := mul_div_cancel₀ _ pos.ne'
  have h : d ≤ G := (div_le_iff₀ pos).mpr
    ((mul_le_mul_of_nonneg_right hη hG).trans_eq (mul_comm _ _))
  have hv : ‖η⁻¹ • p‖ ≤ d := torus_profile_slope_bound pos (by rwa [factor])
  refine (run z G le_rfl d h (η⁻¹ • p) hv
    (fun y => History.speed (ε*G) p (offset z y)) ?_).2
  intro y
  rw [torus_sheet_clock_of_slope z d p pos y,factor]

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.on_pencil
