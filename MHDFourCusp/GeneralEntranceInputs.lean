import MHDFourCusp.GeneralEntranceEnergy

/-!
# Feeding the normalized entrance and all three initial currents into the maximal cut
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

/-- All hypotheses away from the incoming face are kept together in the
prefix regularity and collar estimate. The energy is evaluated with the
minimum of this cut and the positive time length selected by its atlas. -/
theorem FieldFace.inputs (h : FieldFace B q η r D V L A N K)
    (z : Angles) (he : η ∈ Ioc 0 1) (hs : η*d ≤ 1/12) (hv : ‖v‖ ≤ d)
    (hN : 23 ≤ N) (row : q.e = e.scaled η)
    (plan : LowerMatrix.Plan G L₁ H₁ c Λ ν₀ Δ)
    (prof : LowerMatrix.Profile cut (Δ*η^2))
    (test : StripNorm.UniformTest (symbols e) Top.form K M H)
    (fee : initialCost N M H (uniformClockCost N A) Δ * η^2 ≤ E)
    (hB : uniformClockCost 13 L ≤ B₀)
    (hw : 0 < Δ*η^2) (hT : 0 < T)
    (sub : Icc (entryBox hw (le_refl 0)).lo (entryBox hw (le_refl 0)).hi ⊆ Icc B.lo B.hi) :
    let k := canonicalCut q B (Cartesian.time 2) (torusProfile z d v) cut N ν₀ η
    (∀ s (hs : s ∈ Ico 0 T), let b := entryBox hw hs.1
      b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) ∧ k.CollarJets b Y) →
    k.FieldInputs B hw hT K η r D (uniformClockCost 2 V) ρ B₀ E Y := by
  intro k reg
  let b := entryBox hw hT.le
  have eq (y : Space) : k.F (event 0 y) = event B.start y := by
    change affineClock (Cartesian.time 2) (B.start • dt) (lowerLapse (torusProfile z d v) η)
      (event 0 y) = _
    rw [affine_entrance]
    exact entranceClock_zero _ _ _ _
  have smooth (y : Cell b) : Smooth q (event B.start y) := by
    rw [← eq]
    exact ((reg 0 (left_mem_Ico.mpr hT)).1 0 ⟨le_rfl,le_rfl⟩ y y.property).self_of_nhds
  refine ⟨?_,reg,Or.inl ?_,fun y => (h.static y (sub y.property)).region,?_,?_,?_⟩
  · intro y hy p
    have a := h.static y hy
    exact ⟨a.low,a.close,a.tilt⟩
  · intro y y' same
    exact h.angular ⟨y,sub y.property⟩ ⟨y',sub y'.property⟩ same
  · intro y α hα
    exact (clock_face_jets z he.1.le hs hv h.two (sub y.property) (smooth y)).1 α hα
  · intro y α hα
    exact ((clock_face_jets z he.1.le hs hv h.initial (sub y.property) (smooth y)).1 α hα).trans hB
  · refine (cut_price (k := k) (b := b) he hN rfl rfl rfl rfl ?_).trans fee
    intro y
    exact field_energy_input z he hs hv h.high (sub y.property) (smooth y) row
      (h.static y (sub y.property)) (h.cap y (sub y.property)) plan prof test

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.FieldFace.inputs
