import MHDFourCusp.GeneralEntranceMatch

/-!
# The initial joint energy at a general pressure entrance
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

theorem field_energy_input (z : Angles) (he : η ∈ Ioc 0 1)
    (hs : η*d ≤ 1/12) (hv : ‖v‖ ≤ d)
    (h : FaceJets B q η N A) {y : Space} (hy : y ∈ Icc B.lo B.hi)
    (smooth : Smooth q (event B.start y)) (row : q.e = e.scaled η)
    (p : Static q (event B.start y) η D r K)
    (cap : q.J (event B.start y) ≤ 1)
    (plan : LowerMatrix.Plan G L₁ H₁ c Λ ν₀ Δ)
    (prof : LowerMatrix.Profile cut (Δ*η^2))
    (test : StripNorm.UniformTest (symbols e) Top.form K M H) :
    let F := affineClock (Cartesian.time 2) (B.start • dt) (lowerLapse (torusProfile z d v) η)
    Input q F cut (ν₀/η) N η M H (uniformClockCost N A) (event 0 y) := by
  intro F
  have hf : ContDiff ℝ ∞ F := by
    unfold F
    rw [affine_entrance]
    exact entranceClock_smooth _ _ (torusProfile_smooth _ _ _)
  have eq : F (event 0 y) = event B.start y := by
    unfold F
    rw [affine_entrance]
    exact entranceClock_zero _ _ _ _
  have hq : Smooth q (F (event 0 y)) := eq.symm ▸ smooth
  refine ⟨⟨e,K,row,test,?_⟩,
    hf.continuous.continuousAt.tendsto.eventually hq.valid_germ,
    hq.packed.comp _ hf.contDiffAt,eq.symm ▸ cap,?_,
    (clock_face_jets z he.1.le hs hv h hy smooth).2⟩
  · rw [eq]
    exact p.region (Metric.mem_closedBall_self (pow_nonneg he.1.le _))
  · dsimp only
    rw [eq]
    exact graph_multiplier he smooth.valid p.speed p.tilt plan prof

/-- The two and thirteen derivative bounds can be chosen independently of
the highest order. All data live on the same parent face. -/
structure FieldFace (B : Box) (q : Chart) (η r D V L A : ℝ) (N : ℕ)
    (K : Set Q) : Prop where
  static : ∀ z ∈ Icc B.lo B.hi, Static q (event B.start z) η D r K
  cap : ∀ z ∈ Icc B.lo B.hi, q.J (event B.start z) ≤ 1
  angular : ∀ y z : Cell B, y.val 0 = z.val 0 →
    |q.J (event B.start y) - q.J (event B.start z)| ≤ η^5
  two : FaceJets B q η 2 V
  initial : FaceJets B q η 13 L
  high : FaceJets B q η N A

theorem FieldFace.transfer (h : FieldFace B f η r D V L A N K)
    (m : MatchesFace B f B q) (pos : ∀ y ∈ Icc B.lo B.hi, q.Φ =ᶠ[𝓝 (event B.start y)] f.Φ) :
    FieldFace B q η r D V L A N K := by
  have eq (y) (hy : y ∈ Icc B.lo B.hi) :
      q.J (event B.start y) = f.J (event B.start y) :=
    congrArg (fun v : Q => v.2.1.1) (m.state_germ y hy).eq_of_nhds
  refine ⟨fun y hy => field_match (m.state_germ y hy) (h.static y hy),
    fun y hy => (eq y hy).trans_le (h.cap y hy),?_,jets_match m pos h.two,
    jets_match m pos h.initial,jets_match m pos h.high⟩
  intro y z h₀
  rw [eq _ y.property,eq _ z.property]
  exact h.angular y z h₀

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.field_energy_input
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.FieldFace.transfer
