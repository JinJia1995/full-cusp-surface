import MHDFourCusp.GeneralSideExtend

/-!
# Closing both continuation conditions for the centered terminal pencil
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
open General (background fields)
open General.Entry.Sample (scaled_twice across_units)
open GraphVector.Centered (Branch Room)
open GraphVector.FixedWall (restart_threshold_at)
variable {β C κ : ℝ}
open General.Entry.Sample (Atlas Levels)
open General.Entry (Sample)
variable {t : Atlas c₀ B₁ J₁ R} {F J : ℝ} {k n M₁ : ℕ}

theorem solve (h : Levels t m N) (site : s ∈ t.sites i) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hr : 0 < ρ) (safe : General.Slab.Safe ρ) (hA : 0 ≤ A) (hD : 0 ≤ D) :
    ∃ (Δ : ℝ) (hΔ : 0 < Δ) (E : ℝ),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ η ∈ Icc ε (s.τ*ε), ∃ H ≥ (0:ℝ),
      ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
        {B : Box} {q : Chart} {β : ℝ},
        Greatest u → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
        Aligned s u B q β δ ε η A D (2*N+7) →
        Contacts u B q i ε R (s.p.paid i s.hκ δ hΔ E R) N m H := by
  obtain ⟨Δ,hΔ,all⟩ := terminal h site hd
  have hn := h.order
  obtain ⟨C,hC,Y,hY,side⟩ := side_envelope s (show 4 ≤ N by omega) hd.1 hΔ hA D
    (half_pos hr) (safe.shrink (half_le_self hr.le))
  obtain ⟨E,run⟩ := all A Y hY
  have move := extend s (show 16 ≤ N by omega) hD hC hY hr safe
  refine ⟨Δ,hΔ,E,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,side,across_units move s.τ,run]
    with ε he start restart work
  intro η hη
  obtain ⟨H,hH,finish⟩ := work η hη
  refine ⟨H,hH,?_⟩
  intro S g u B q β hu press sub ready
  have small : Metric.ball (background β) (ρ/2) ⊆ S :=
    (Metric.ball_subset_ball (half_le_self hr.le)).trans sub
  obtain ⟨wall,reg⟩ := start η hη hu press small ready.toIncoming
  exact finish hu (ready.toIncoming.lower (show N ≤ 2*N+7 by omega)).front reg
    (restart η (he.1.trans_le hη.1) hη.2 hu press sub ready wall)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.solve
