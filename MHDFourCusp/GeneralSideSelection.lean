import MHDFourCusp.GeneralSideRates

/-!
# The same signed magnetosonic branches across the ball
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

/-- The branch is fixed before the initial datum and the approximation.
The radius around the physical background only depends on the site. -/
structure FamilyBounds (β : ℝ) where
  data : Family → PencilBounds
  r : Family → ℝ
  D : Family → ℝ
  branch : Family → Eigen
  positive : ∀ i, 0 < r i
  bound : ∀ i, 0 ≤ D i
  plane : ∀ i, ∀ v ∈ Metric.closedBall (background β) (r i),
    (branch i).Magnetosonic i v (gauge i β)

theorem FamilyBounds.row {β : ℝ} (a : FamilyBounds β) (i : Family) (ε : ℝ) :
    ((a.branch i).scaled ε).ℓ = Pressure.row (ε*gauge i β) := by
  have h := (a.plane i _ (Metric.mem_closedBall_self (a.positive i).le)).signed
  change ε⁻¹ • (a.branch i).ℓ = _
  rw [h,Pressure.row,Pressure.row,mul_inv,smul_smul]

theorem site_branch (s : Site c₀ i B₁ J₁ R) {b : fields} (hb : b ∈ s.patch) :
    ∀ v ∈ Metric.closedBall (background b) (s.r/2),
      (s.e.scaled (gauge i b)).Magnetosonic i v (gauge i b) := by
  intro v hv
  have sub : dist (background b) s.u < s.r/4 := hb.1
  have h : v ∈ Metric.closedBall s.u s.r := by
    rw [Metric.mem_closedBall] at hv ⊢
    exact (dist_triangle v (background b) s.u).trans (by linarith [s.lens.pos])
  simpa only [mul_one] using (s.lens.plane v h).scale (General.gauge_ne i b.property)

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.FamilyBounds.row
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.site_branch
