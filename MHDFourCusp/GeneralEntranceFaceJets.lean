import MHDFourCusp.GeneralEntranceStatic

/-!
# Ordinary and normalized derivative bounds on the parent face in every larger unit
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
local notation (name := entryFaceJets) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart)
open PressureWord.LowerMatrix (normalized)
open MHDFourCusp.Terminal.EntranceCell.Dilation (Ordinary)
open PressureEnergy (Box)
variable {e : Eigen} {u : State} {r : ℝ}

structure FaceJets (b : Box) (q : Chart) (η : ℝ) (j : ℕ) (A : ℝ) : Prop where
  ordinary : ∀ z ∈ Icc b.lo b.hi, Ordinary q (PressureEnergy.event b.start z) j A
  scaled : ∀ z ∈ Icc b.lo b.hi, ∀ α : Word, α.length ≤ j →
    ‖PressureWord.jet α (normalized η ∘ PressureWord.state q) (PressureEnergy.event b.start z)‖ ≤ A

theorem Window.face_jets (w : Window i e u r) (c : PlaneBounds) (B : ℝ) {j : ℕ}
    (hJ : 1 < J) (hk : j+1 ≤ k) (hN : j ≤ N) (h₂ : 2 ≤ k) (hn : 51*(j+1)+3 ≤ n) :
    ∃ A ≥ (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      dist (background s.b) u ≤ r/2 → ∀ {δ : ℝ} (hd : 0 < δ), δ < s.ρ/2 →
      ∀ η ≥ ε, FaceJets (s.face hd) (s.chart e) η j A := by
  obtain ⟨A,hA,price⟩ := uniform_ordinary c B hk hN hn hJ h₂ w.toBranchOn
  refine ⟨A,hA,?_⟩
  filter_upwards [fit_window c i B N hJ h₂ (show 2 ≤ n by omega) w.pos] with ε fit
  rintro s rfl hb δ hd hr η hη
  constructor
  · intro z hz
    rw [s.face_target hd hr z hz]
    let v := s.onFace hd hr z hz
    exact (price v (fit v rfl u hb)).1
  intro z hz α hα
  rw [s.face_target hd hr z hz]
  let v := s.onFace hd hr z hz
  have both := fit v rfl u hb
  have smooth := v.packed_smooth h₂ (by omega) hJ w.toBranchOn both
  exact (normalized_jet_anti smooth s.pos hη α).trans ((price v both).2.2 α hα)

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Window.face_jets
