import MHDFourCusp.GeneralSideFour
import MHDFourCusp.GeneralIncomingCover

/-!
# Finite set of bounds and simultaneous orientation before choosing any amplitude
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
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

open General.Comparison (IncomingBounds IncomingChoice incoming_ready oriented_site)

theorem Measurements.choose_incoming (a : Measurements t δ F J ρ M₁ k n m)
    {j : ℕ} (hj : 1 ≤ j)
    {W : Family → PencilBounds → ℝ → ℝ → Prop}
    (ev : ∀ i d r, 0 < r → ∀ᶠ ε in 𝓝[>] (0:ℝ), W i d r ε) :
    ∃ C : Set (PencilBounds × IncomingBounds), C.Finite ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ β ∈ fields,
      ∃ b : FamilyBounds β, (∀ i, W i (b.data i) (b.r i) ε) ∧
        IncomingChoice C b j ε ∧ Realizes b δ F J ρ B₁ J₁ c₀ M₁ k n m ε := by
  choose c price using fun i (s : ↥(t.sites i)) => incoming_ready i (a.data i s s.property) hj
  let options := fun p : Σ i, ↥(t.sites i) =>
    (a.data p.1 p.2.val p.2.property,c p.1 p.2)
  refine ⟨Set.range options,Set.finite_range options,?_⟩
  filter_upwards [a.active,eventually_all.mpr fun i => eventually_all.mpr fun s : ↥(t.sites i) =>
    ev i (a.data i s s.property) _ (half_pos s.val.lens.pos),
    eventually_all.mpr fun i => eventually_all.mpr (price i),
    eventually_all.mpr fun i => eventually_all.mpr fun s : ↥(t.sites i) =>
      oriented_site s.val (a.data i s s.property).M] with ε read fees ready wave β hb
  let b : fields := ⟨β,hb⟩
  choose s hs patch using fun i => t.cover i b
  choose D hD get using fun i => read i (s i) (hs i) b (patch i)
  let v : FamilyBounds β := ⟨fun i => a.data i _ (hs i),fun i => (s i).r/2,D,
    fun i => (s i).e.scaled (gauge i β),fun i => half_pos (s i).lens.pos,hD,
    fun i => site_branch (b := b) (s i) (patch i)⟩
  refine ⟨v,fun i => fees i ⟨s i,hs i⟩,?_,v.realizes get⟩
  intro i
  let a₁ : ↥(t.sites i) := ⟨s i,hs i⟩
  exact ⟨c i a₁,⟨⟨i,a₁⟩,rfl⟩,ready i a₁,wave i a₁ b (patch i)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Measurements.choose_incoming
