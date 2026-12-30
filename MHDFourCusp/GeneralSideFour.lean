import MHDFourCusp.GeneralSideSelection

/-!
# Four pencils in a single classical development
-/
set_option autoImplicit false
set_option maxHeartbeats 350000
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

structure FourPencils (u : Development (Cauchy.problem S g)) (a : FamilyBounds β)
    (ε : ℝ) (t x : Family → ℝ) (m : ℕ) where
  T : Family → Angles → ℝ
  Y : Family → Angles → Point
  get : ∀ i, MeasuredPencil u i (a.data i) (a.branch i) β ε (t i) (x i) m (a.D i) (T i) (Y i)

def Realizes (a : FamilyBounds β) (δ F J ρ B₁ J₁ : ℝ) (c₀ : General.PlaneBounds)
    (M₁ k n m : ℕ) (ε : ℝ) : Prop :=
  ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {t x : Family → ℝ} {σ w₁ : ℝ}, δ < σ/2 → Greatest u → S ⊆ Ω →
    Metric.ball (background β) ρ ⊆ S →
    (∀ i, Sampled c₀ i F J M₁ k n B₁ J₁ w₁ β ε σ (t i) (x i) u) →
    Nonempty (FourPencils u a ε t x m)


theorem FamilyBounds.realizes (a : FamilyBounds β)
    (r : ∀ i, ∀ {τ x σ w₁ : ℝ} {S : Set State} {g : Cauchy.Datum}
      {u : Development (Cauchy.problem S g)}, δ < σ/2 → Greatest u → S ⊆ Ω →
      Metric.ball (background β) ρ ⊆ S → Sampled c₀ i F J M₁ k n B₁ J₁ w₁ β ε σ τ x u →
      ∃ T Y, Nonempty (MeasuredPencil u i (a.data i) (a.branch i) β ε τ x m (a.D i) T Y)) :
    Realizes a δ F J ρ B₁ J₁ c₀ M₁ k n m ε := by
  intro S g u t x σ w₁ hr hu press room sites
  choose T Y hits using fun i => r i (τ := t i) (x := x i) (σ := σ) (w₁ := w₁)
    (S := S) (g := g) (u := u) hr hu press room (sites i)
  exact ⟨⟨T,Y,fun i => Classical.choice (hits i)⟩⟩

theorem Measurements.select (a : Measurements t δ F J ρ M₁ k n m)
    {W : Family → PencilBounds → ℝ → ℝ → Prop}
    (read : ∀ i, ∀ (s : Site c₀ i B₁ J₁ R) (hs : s ∈ t.sites i),
      Readings s (a.data i s hs) δ F J ρ M₁ k n m ε)
    (fees : ∀ i, ∀ s : ↥(t.sites i), W i (a.data i s s.property) (s.val.r/2) ε)
    (β : ℝ) (hb : β ∈ fields) :
    ∃ b : FamilyBounds β, (∀ i, W i (b.data i) (b.r i) ε) ∧
      Realizes b δ F J ρ B₁ J₁ c₀ M₁ k n m ε := by
  let b : fields := ⟨β,hb⟩
  choose s hs patch using fun i => t.cover i b
  choose D hD get using fun i => read i (s i) (hs i) b (patch i)
  let v : FamilyBounds β := ⟨fun i => a.data i _ (hs i),fun i => (s i).r/2,D,
    fun i => (s i).e.scaled (gauge i β),fun i => half_pos (s i).lens.pos,hD,
    fun i => site_branch (b := b) (s i) (patch i)⟩
  refine ⟨v,fun i => fees i ⟨s i,hs i⟩,?_⟩
  exact v.realizes get

theorem Measurements.realizes (a : Measurements t δ F J ρ M₁ k n m)
    {W : Family → PencilBounds → ℝ → ℝ → Prop}
    (ev : ∀ i d r, 0 < r → ∀ᶠ ε in 𝓝[>] (0:ℝ), W i d r ε) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ β ∈ fields,
      ∃ b : FamilyBounds β, (∀ i, W i (b.data i) (b.r i) ε) ∧
        Realizes b δ F J ρ B₁ J₁ c₀ M₁ k n m ε := by
  filter_upwards [a.active,eventually_all.mpr fun i => eventually_all.mpr fun s : ↥(t.sites i) =>
    ev i (a.data i s s.property) _ (half_pos s.val.lens.pos)] with ε read fees
  exact a.select (W := W) read fees

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Measurements.realizes
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.FamilyBounds.realizes
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Measurements.select
