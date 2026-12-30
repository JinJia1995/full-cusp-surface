import MHDFourCusp.GeneralSideOpen
import MHDFourCusp.GeneralEntranceInterior
import MHDFourCusp.GeneralEntranceTerminal

/-!
# A spectral margin and open smoothness on the incoming labels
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

open General.Entry.Sample (radiusSet)
open MHDFourCusp.Terminal.EntranceCell.Dilation (Ordinary)

theorem branch_live (s : Site c₀ i B₁ J₁ R) :
    ∀ y ∈ Metric.closedBall (s.u,0) s.r,
      (s.e.scaled s.d).Regular y ∧ ContDiffAt ℝ ∞ (s.e.scaled s.d).speed y ∧
        ContDiffAt ℝ ∞ (s.e.scaled s.d).vector y := by
  intro y hy
  have h := s.lens.signed_spectrum s.scale hy
  exact ⟨h.regular,h.speed,h.vector⟩

theorem face_margin (h : s.Front u B q δ ε η A N) (y : Space) (hy : y ∈ Icc B.lo B.hi) :
    dist (q.args (event B.start y)) (s.u,0) ≤ s.r/2 :=
  Metric.mem_closedBall.mp ((h.energy.fields.static y hy).region
    (Metric.mem_closedBall_self (pow_nonneg (sq_nonneg η) 2 |>.trans_eq
      (show (η^2)^2 = η^4 by ring)))).2

theorem face_reg (h : s.Front u B q δ ε η A N) :
    B.On (Smooth q) ∧ (∀ j : Axis, Function.Periodic q.u ((2*Real.pi) • dy j)) := by
  obtain ⟨_,ok,_⟩ := h.physical
  refine ⟨ok.smooth,?_⟩
  intro j
  have per : B.shift j = (2*Real.pi) • dy j := by
    rw [Box.shift,h.actual.rate.right,h.actual.rate.left,
      CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
    rfl
  rw [← per]
  exact ok.solution j

theorem face_open (h : s.Front u B q δ ε η A N)
    (smooth : ∀ y ∈ Icc B.lo B.hi, ∀ᶠ p in 𝓝 (q.graph (event B.start y)), ContDiffAt ℝ ∞ q.u p)
    (y : Space) (hy : y ∈ Icc B.lo B.hi) :
    ∀ᶠ p in 𝓝 (event B.start y), Smooth q p :=
  Collar.open_in_ball (branch_live s) h.row
    ((face_reg h).1 _ (left_mem_Icc.mpr B.time) y hy)
    ((face_margin h y hy).trans_lt (half_lt_self s.lens.pos)) (smooth y hy)

theorem face_words (h : FaceJets B q η N A) (hm : m ≤ N) (y : Space) (hy : y ∈ Icc B.lo B.hi) :
    ∀ β : Word, 0 < β.length → β.length ≤ m →
      ‖jet β (state q) (event B.start y)‖ ≤ A ∧ ‖jet β q.Φ (event B.start y)‖ ≤ A := by
  intro β hp hb
  rw [Real.norm_eq_abs]
  exact ⟨(h.ordinary y hy).packed β (hb.trans hm),
    (h.ordinary y hy).position β (by omega) hp⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.branch_live
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.face_margin
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.face_reg
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.face_open
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.face_words
