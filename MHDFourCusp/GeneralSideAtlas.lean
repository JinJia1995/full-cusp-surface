import MHDFourCusp.GeneralSideBounds

/-!
# A common pressure cell for all four finite covers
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
open General (gauge)
open Fiber (Budget)

/-- One choice per member of the finite spectral cover. None of the
widths or the low constants depend on the amplitude. -/
structure Costs (t : Atlas c₀ B₁ J₁ R) (δ F J ρ : ℝ) (M₁ k n m N : ℕ) where
  hd : 0 < δ
  bounds : ∀ i, ∀ s ∈ t.sites i, ContactBounds s δ
  active : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∀ (s : Site c₀ i B₁ J₁ R) (hs : s ∈ t.sites i),
    (bounds i s hs).Works F J ρ M₁ k n m N ε

theorem uniform_costs (h : Levels t m N) (F : ℝ) (hJ : 1 < J)
    (hr : 0 < ρ) (safe : General.Slab.Safe ρ)
    (hk : 2*N+8 ≤ k) (hM : 2*N+7 ≤ M₁) (hn : 51*(2*N+8)+3 ≤ n) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Nonempty (Costs t δ F J ρ M₁ k n m N) := by
  have all := t.eventually_all_sites (W := fun _ s δ => ∃ a : ContactBounds s δ,
      ∀ᶠ ε in 𝓝[>] (0:ℝ), a.Works F J ρ M₁ k n m N ε)
    (fun _ _ hs => costs h hs F hJ hr safe hk hM hn)
  filter_upwards [self_mem_nhdsWithin,all] with δ hd cases
  choose a there using cases
  refine ⟨⟨hd,a,?_⟩⟩
  apply eventually_all.mpr
  intro i
  have both : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : ↥(t.sites i),
      (a i s.val s.property).Works F J ρ M₁ k n m N ε :=
    eventually_all.mpr fun s => there i _ s.property
  exact both.mono fun _ ok s hs => ok ⟨s,hs⟩

theorem Costs.common (a : Costs t δ F J ρ M₁ k n m N)
    {W : ∀ i, ∀ (s : Site c₀ i B₁ J₁ R), ContactBounds s δ → ℝ → Prop}
    (h : ∀ i, ∀ (s : Site c₀ i B₁ J₁ R) (hs : s ∈ t.sites i),
      ∀ᶠ ε in 𝓝[>] (0:ℝ), W i s (a.bounds i s hs) ε) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∀ (s : Site c₀ i B₁ J₁ R) (hs : s ∈ t.sites i),
      W i s (a.bounds i s hs) ε := by
  apply eventually_all.mpr
  intro i
  have both : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : ↥(t.sites i),
      W i s.val (a.bounds i s.val s.property) ε :=
    eventually_all.mpr fun s => h i _ s.property
  exact both.mono fun _ ok s hs => ok ⟨s,hs⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.uniform_costs
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Costs.common
