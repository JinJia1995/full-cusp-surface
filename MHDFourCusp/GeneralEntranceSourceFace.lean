import MHDFourCusp.GeneralEntranceLaunch

/-!
# Angular source data and periodicity on the whole parent entrance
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
open General.Entry.Sample (reserve)
open MHDFourCusp.Terminal.EntranceCell.Compression (physical_prefix_representation)

theorem source_face (h : s.Front u B q δ ε η A N) (hu : Greatest u)
    (he : 0 < ε) (small : s.p.C*ε ≤ i.k/50) :
    (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) ∧
    Fiber.Source u q B.start ε (i.k/2) (reserve B₁ J₁/2) s.p.words B.lo B.hi := by
  have start := left_mem_Icc.mpr h.later.le
  have smooth (y : Cell B) : Smooth q (event B.start y) := by
    obtain ⟨_,ok,_⟩ := h.physical
    exact ok.smooth _ start y y.property
  have low := (accurate_window he small h.actual.accurate).1
  refine ⟨?_,smooth,fun y => ?_,fun y => ?_,fun y => ?_,fun y => ?_⟩
  · intro j
    have per : B.shift j = (2*Real.pi) • dy j := by
      rw [Box.shift,h.actual.rate.right,h.actual.rate.left,
        CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
      rfl
    rw [← per]
    obtain ⟨_,ok,_⟩ := h.physical
    exact ok.coordinate j
  · exact (physical_prefix_representation h.physical hu h.positive start y.property).2.1
  · exact (mul_le_mul_of_nonneg_right (by linarith only [i.k_pos] : i.k/2 ≤ (49/50)*i.k)
      (pow_pos he 51).le).trans (low y y.property)
  · rw [mul_div_cancel₀ _ two_ne_zero]
    exact h.actual.curve y y.property
  · have w := h.actual.angular y y.property
    exact ⟨fun β hβ => (w.ordinary β hβ).trans (le_add_of_nonneg_right zero_le_one),
      w.angles⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.source_face
