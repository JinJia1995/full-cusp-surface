import MHDFourCusp.GeneralSideBand

/-!
# Finite choices of the background constants before taking a common small amplitude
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
variable {β C κ : ℝ}
open General.Entry.Sample (Atlas Levels)
open General.Entry (Sample)
variable {t : Atlas c₀ B₁ J₁ R} {F J : ℝ} {k n M₁ : ℕ}
open General (gauge)
open Fiber (Budget)

open Fiber (PencilBounds MeasuredPencil BranchBounds branch_cost)
open General.Entry (eventually_small)
open General.Entry.Sample (placement reserve)
open General.Comparison (Sampled)
variable {σ w₁ : ℝ}

structure Measurements (t : Atlas c₀ B₁ J₁ R) (δ F J ρ : ℝ) (M₁ k n m : ℕ) where
  hd : 0 < δ
  data : ∀ i, ∀ s ∈ t.sites i, PencilBounds
  active : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∀ (s : Site c₀ i B₁ J₁ R) (hs : s ∈ t.sites i),
    Readings s (data i s hs) δ F J ρ M₁ k n m ε

theorem Costs.measure (a : Costs t δ F J ρ M₁ k n m N)
    (hJ : 1 < J) (hk : 12 ≤ k) (hN : 11 ≤ M₁) (hn : 112 ≤ n) :
    Nonempty (Measurements t δ F J ρ M₁ k n m) := by
  choose b _ _ _ ev using fun i s hs => (a.bounds i s hs).read F hJ hk hN hn ρ m N
  refine ⟨⟨a.hd,b,?_⟩⟩
  filter_upwards [a.active,eventually_all.mpr fun i =>
    eventually_all.mpr fun s : ↥(t.sites i) => ev i _ s.property] with ε use read
  exact fun i s hs => read i ⟨s,hs⟩ (use i s hs)

theorem Measurements.common (a : Measurements t δ F J ρ M₁ k n m)
    {W : Family → PencilBounds → ℝ → Prop} (ev : ∀ i d, ∀ᶠ ε in 𝓝[>] (0:ℝ), W i d ε) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∀ s (hs : s ∈ t.sites i), W i (a.data i s hs) ε := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun s : ↥(t.sites i) =>
    ev i (a.data i s s.property)] with ε all
  exact fun i s hs => all i ⟨s,hs⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Costs.measure
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Measurements.common
