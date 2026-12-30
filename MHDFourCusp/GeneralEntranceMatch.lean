import MHDFourCusp.GeneralEntranceFaceJets
import MHDFourCusp.TiltedJointEntryCut
import MHDFourCusp.GeneralFlowInput

/-!
# Transferring the first derivatives and the two jet prices to a matching chart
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

theorem field_match {x : Point} (g : state q =ᶠ[𝓝 x] state f) (h : Static f x η D r K) :
    Static q x η D r K := by
  have he : gradient (state q) x = gradient (state f) x := by
    funext j
    rw [gradient,step,Chain.directional,g.fderiv_eq]
    rfl
  have eq : q.U x = f.U x := congrArg (fun v : Q => v.1) g.eq_of_nhds
  constructor
  · unfold SmallCoefficient.Low
    rw [g.eq_of_nhds,he]
    exact h.low
  · rw [eq]; exact h.close
  · rw [g.eq_of_nhds]; exact h.tilt
  · rw [eq]; exact h.speed
  · rw [g.eq_of_nhds]; exact h.region

theorem jets_match (m : MatchesFace B f B q)
    (pos : ∀ y ∈ Icc B.lo B.hi, q.Φ =ᶠ[𝓝 (event B.start y)] f.Φ)
    (h : FaceJets B f η j A) : FaceJets B q η j A := by
  constructor
  · intro y hy
    constructor
    · intro α ha
      rw [(jet_congr (m.state_germ y hy) α).eq_of_nhds]
      exact (h.ordinary y hy).packed α ha
    · intro α ha hp
      rw [(jet_congr (pos y hy) α).eq_of_nhds]
      exact (h.ordinary y hy).position α ha hp
  intro y hy α ha
  rw [(jet_congr ((m.state_germ y hy).fun_comp (normalized η)) α).eq_of_nhds]
  exact h.scaled y hy α ha

theorem clock_face_jets (z : Angles) (he : 0 ≤ η) (hs : η*d ≤ 1/12) (hv : ‖v‖ ≤ d)
    (h : FaceJets B q η j A) {y : Space} (hy : y ∈ Icc B.lo B.hi)
    (smooth : Smooth q (event B.start y)) :
    let F := affineClock (Cartesian.time 2) (B.start • dt) (lowerLapse (torusProfile z d v) η)
    (∀ α : Word, α.length ≤ j →
      ‖jet α (normalized η ∘ state q ∘ F) (event 0 y)‖ ≤ uniformClockCost j A) ∧
    (∀ α : Word, 0 < α.length → α.length ≤ j →
      ‖Recovery.Product.pulledStateJet q F α (event 0 y)‖ ≤ uniformClockCost j A ∧
      ‖Recovery.Product.pulledPositionJet q F α (event 0 y)‖ ≤ uniformClockCost j A) := by
  rw [affine_entrance]
  intro F
  constructor
  · exact torus_clock_jet_uniform (f := normalized η ∘ state q) (t₀ := B.start) (y := y)
      z he hs hv ((normalized_smooth η).contDiffAt.comp _ smooth.packed) (h.scaled y hy)
  intro α hp ha
  refine ⟨torus_clock_jet_uniform z he hs hv smooth.packed (h.ordinary y hy).packed α ha,
    torus_clock_jet_uniform_of_pos z he hs hv smooth.graph ?_ α ha hp⟩
  intro β hb hpos
  rw [Real.norm_eq_abs]
  exact (h.ordinary y hy).position β (hb.trans (Nat.le_succ _)) hpos

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.field_match
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.jets_match
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.clock_face_jets
