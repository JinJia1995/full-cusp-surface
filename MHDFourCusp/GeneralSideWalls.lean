import MHDFourCusp.GeneralSideIncoming

/-!
# Uniform open smoothness and all collar derivatives for actual developments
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
open Fiber (atLabel)
open Fiber.CollarInverse (chart_foot_data incoming_lift fundamental_shift label_translate shift_graph)
open General (background fields)
open General.Entry.Sample (reserve)
open MHDFourCusp.Terminal.EntranceCell.Compression (physical_prefix_representation)
variable {β : ℝ}

open General.Entry.Sample (across_units)
open Cartesian (time spaceProj)

structure Walls (u : Development (Cauchy.problem S g)) (B : Box) (q : Chart)
    (β ρ η Δ C : ℝ) (N : ℕ) : Prop where
  disks : Disks u B q η Δ C N
  range : ∀ y ∈ CartesianEnergy.cell (Δ*η^2), Δ*η^2/4 ≤ |y 0| →
    ∀ p, B.start ≤ time 2 p → time 2 p - B.start ≤ 6*η^50 →
      ‖spaceProj 2 p - Collar.foot q B.start y‖ ≤ η^8/4 →
      q.u p ∈ Metric.ball (background β) ρ

theorem side_envelope (s : Site c₀ i B₁ J₁ R) (hN : 4 ≤ N)
    (hd : 0 < δ) (hΔ : 0 < Δ) (hA : 0 ≤ A) (D : ℝ)
    (hr : 0 < ρ) (safe : General.Slab.Safe ρ) :
    ∃ C ≥ (0:ℝ), ∃ Y ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ η ∈ Icc ε (s.τ*ε),
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
        {B : Box} {q : Chart} {β : ℝ},
        Greatest u → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
        Incoming s u B q β δ ε η A D (2*N+7) →
        Walls u B q β ρ η Δ C N ∧ ∀ w : Run u B q η Δ R N, w.Regular Y := by
  obtain ⟨C,hC,disk⟩ := Collar.disks_in hΔ s.hκ
    (show 0 ≤ (4:ℝ)^(2*N+7)*A by positivity) D hr safe (half_lt_self hd)
    (show 1 ≤ 2*N+1 by omega)
  obtain ⟨Y,hY,test⟩ := regular_from_disks s hA C hN
  have width : ∀ᶠ η : ℝ in 𝓝 0, Δ*η^2 < δ/2 :=
    (continuousAt_const.mul (continuousAt_id.pow 2)).eventually_lt continuousAt_const
      (by simpa using half_pos hd)
  refine ⟨C,hC,Y,hY,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,across_units disk s.τ,across_units test s.τ,
    across_units (width.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))) s.τ]
    with ε he disks reg size
  intro η hη S g u B q β hu press sub inc
  obtain ⟨data,old⟩ := entry_foot inc.front hu hA inc.close
  have pos := he.1.trans_le hη.1
  have wall (y : Space) (hy : y ∈ CartesianEnergy.cell (Δ*η^2)) (away : Δ*η^2/4 ≤ |y 0|) :=
    disks η pos hη.2 β inc.field u q B.start y hu press sub inc.eq inc.front.positive data old away
      ((CartesianEnergy.mem_cell.mp hy).1.trans (size η pos hη.2).le)
  have full : Walls u B q β ρ η Δ C N := ⟨fun y hy far => (wall y hy far).1,
    fun y hy far => (wall y hy far).2⟩
  exact ⟨full,reg η pos hη.2 (show 2*N ≤ 2*N+7 by omega) inc.front inc.near full.disks⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.side_envelope
