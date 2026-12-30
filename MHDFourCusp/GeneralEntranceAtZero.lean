import MHDFourCusp.GeneralEntranceScalar

/-!
# The minimum, first time jet and clock words at physical amplitude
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

theorem entry_zero (t : Trial u q B.start i η α w) (y : Cell b) :
    t.F (event 0 y) = event B.start y := by
  rw [show t.F (event 0 y) = event (B.start+0*α y) y from t.clock 0 y,zero_mul,add_zero]

theorem entry_smooth (t : Trial u q B.start i η α w) (y : Cell b) :
    Smooth t.q (event B.start y) := by
  rw [← entry_zero t y]
  exact (t.data 0 ⟨le_rfl,t.pos⟩ y).1

theorem entry_first (t : Trial u q B.start i η α w) (y : Cell b) :
    (jet [none] (state t.q ∘ t.F) (event 0 y)).2.1.1 =
      α y * jet [none] t.q.J (event B.start y) := by
  have h := (t.data 0 ⟨le_rfl,t.pos⟩ y).2.2.2.1.self_of_nhds
  exact entry_rate_eq (F := t.F) (q := t.q) (q₀ := t.q) (y := y.val)
    (t₀ := B.start) (g := α y) (.of_forall (fun s => t.clock s y))
    (h.differentiableAt (by simp)) (.rfl)
    ((entry_smooth t y).packed.snd.fst.fst.differentiableAt (by simp))

theorem entry_low (t : Trial u q B.start i η α w) (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi)
    (hz : (0:Space) ∈ Icc b.lo b.hi)
    (upper : ∀ z ∈ Icc B.lo B.hi, z 0 = 0 → t.q.J (event B.start z) ≤ (51/50)*i.k*ε^51) :
    packedMin b.lo b.hi (Cartesian.spatial 2) Cartesian.e none (state t.q ∘ t.F) 0 ≤
      (51/50)*i.k*ε^51 := by
  let y : Cell b := ⟨0,hz⟩
  change sInf (range (fun y : Cell b => t.q.J (t.F (event 0 y)))) ≤ _
  have l : BddBelow (range (fun y : Cell b => t.q.J (t.F (event 0 y)))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨z,rfl⟩
    exact (t.data 0 ⟨le_rfl,t.pos⟩ z).1.valid.positive.le
  refine (csInf_le l (mem_range_self y)).trans ?_
  change t.q.J (t.F (event 0 y)) ≤ _
  rw [entry_zero]
  exact upper y (sub hz) rfl

theorem physical_jets (t : Trial u q B.start i η α w)
    (clock : t.F = affineClock (Cartesian.time 2) (B.start • dt)
      (lowerLapse (torusProfile z d v) η))
    (he : 0 ≤ η) (hs : η*d ≤ 1/12) (hv : ‖v‖ ≤ d)
    (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi)
    (face : FaceJets B t.q ε 13 L) (hL : uniformClockCost 13 L ≤ w.B₀) :
    ∀ y : Cell b, ∀ β : Word, β.length ≤ 13 →
      ‖jet β (normalUnits ε ∘ (state t.q ∘ t.F)) (event 0 y)‖ ≤ w.B₀ := by
  intro y β hβ
  rw [clock,affine_entrance]
  have smooth := (normalized_smooth ε).contDiffAt.comp _ (entry_smooth t y).packed
  exact (torus_clock_jet_uniform (f := normalized ε ∘ state t.q)
    (t₀ := B.start) (y := y.val) z he hs hv smooth
    (face.scaled y (sub y.property)) β hβ).trans hL

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.entry_zero
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.entry_smooth
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.entry_first
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.entry_low
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.physical_jets
