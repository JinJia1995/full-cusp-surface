import MHDFourCusp.GeneralSideRun

/-!
# Uniform mixed derivatives and open smoothness from the physical disks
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
open MHDFourCusp.Terminal.EntranceCell (change_position_open active_away collarBudget collarBudget_nonneg)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (sectionPoint_eq Represents sectionPoint)
open Fiber (atLabel entranceClock entranceClock_zero)
open Cut (entryBox_cutoff)
open CartesianEnergy (mem_cell)

theorem regular_from_disks (s : Site c₀ i B₁ J₁ R) (hA : 0 ≤ A) (D : ℝ) (hN : 4 ≤ N) :
    ∃ Y ≥ (0:ℝ), ∀ᶠ η : ℝ in 𝓝[>] 0,
    ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
      {B : Box} {q : Chart} {δ ε Δ : ℝ} {m : ℕ}, 2*N ≤ m →
      s.Front u B q δ ε η A m →
      (∀ y ∈ Icc B.lo B.hi, ∀ᶠ p in 𝓝 (q.graph (event B.start y)), ContDiffAt ℝ ∞ q.u p) →
      Disks u B q η Δ D N → ∀ w : Run u B q η Δ R N, w.Regular Y := by
  obtain ⟨C,hC,make⟩ := Collar.cuts_in_ball s.u (s.e.scaled s.d) (Subset.refl _)
    (isCompact_closedBall _ _) (branch_live s) s.lens.pos hA D hN
  have budget := collarBudget_nonneg N hA hC
  have wall := Collar.open_wall_in_ball s.u (s.e.scaled s.d) s.lens.pos (branch_live s)
    C _ budget (show 1 ≤ N by omega)
  refine ⟨_,budget,?_⟩
  filter_upwards [make,wall] with η cut tested
  intro S g u B q δ ε Δ m hm h smooth disks w
  have reg := face_reg h
  have test (a : ℝ) (ha : a ∈ Ico 0 w.T) (y : Space) (hy : y ∈ CartesianEnergy.cell (Δ*η^2)) :
      (∀ᶠ p in 𝓝 (atLabel a y), Smooth w.chart (w.clock p)) ∧
      (Δ*η^2/4 ≤ |y 0| → ∀ β : Word, 0 < β.length → β.length ≤ N →
        ‖jet β (state w.chart ∘ w.clock) (atLabel a y)‖ ≤ collarBudget N A C ∧
        ‖jet β (w.chart.Φ ∘ w.clock) (atLabel a y)‖ ≤ collarBudget N A C) := by
    rw [w.clock_eq]
    have parent := w.sub hy
    have germ : w.chart.Φ =ᶠ[𝓝 (event B.start y)] q.Φ := w.germ y parent
    obtain ⟨base,agree⟩ := change_position_open (q := w.chart) (f := q) rfl rfl germ (face_open h smooth y parent)
    have end₀ : a ≤ 2*η^50 := ha.2.le.trans w.cap
    have through (r) (hr : r ∈ Icc 0 a) := w.traced r ⟨hr.1,hr.2.trans_lt ha.2⟩ y hy
    have margin := face_margin h y parent
    have cuts (far : Δ*η^2/4 ≤ |y 0|) := cut h.row
      (reg.1 _ (left_mem_Icc.mpr B.time) y parent) (h.energy.rate.upper y parent)
      (face_words h.high hm y parent) margin (disks y hy far)
    constructor
    · rcases ha.1.eq_or_lt with eq|positive
      · have start : entranceClock B.start η (torusProfile w.z w.d w.v) (atLabel a y) = event B.start y := by
          rw [← eq]
          exact entranceClock_zero _ _ _ _
        apply (entranceClock_smooth B.start η (torusProfile_smooth w.z w.d w.v)).continuous.continuousAt.tendsto.eventually
        rw [start]
        exact base
      by_cases far : Δ*η^2/4 ≤ |y 0|
      · rw [← agree] at margin
        exact tested (q := w.chart) (f := q) w.z w.small w.hv ⟨positive,end₀⟩ h.row rfl rfl
          germ.eq_of_nhds margin (disks y hy far) (cuts far) through
      have inside : |y 0| < Δ*η^2 := by linarith only [not_le.mp far,abs_nonneg (y 0)]
      exact Collar.neighboring_interior ⟨positive,ha.2⟩ inside (w.periodic h) reg.2 w.z w.v w.d η
        B.start (w.traced a ha y hy)
        (fun r hr a ha ang => w.traced r ⟨hr.1.le,hr.2⟩ a (mem_cell.mpr ⟨ha.le,ang⟩))
    · intro far
      exact (cuts far w.z w.d w.v w.small w.hv a ⟨ha.1,end₀⟩ w.chart rfl rfl
        germ.eq_of_nhds through).2
  intro l hl b
  have onCell (a) (ha : a ∈ Icc b.start b.stop) (y) (hy : y ∈ Icc b.lo b.hi) :=
    test a ⟨ha.1,lt_of_le_of_lt ha.2 hl.2⟩ y hy
  exact ⟨fun a ha y hy => (onCell a ha y hy).1,
    fun a ha y hy active =>
      (onCell a ha y hy).2 (active_away w.width (entryBox_cutoff w.width hl.1) active)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.regular_from_disks
