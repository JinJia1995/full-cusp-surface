import MHDFourCusp.GeneralIncomingReady
import MHDFourCusp.GeneralSideFour

/-!
# Uniform spectral orientation over each magnetic patch
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X)
open FullAtlas (event)
open PressureEnergy (Point Space)
open PressureRows (Eigen label)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth ambient remainder)
open PressureWord.Top.Joint.Fiber.Roof (since attach)
open PressureWord.Top.Joint.EntryEnergy (FamilyBounds)
open CartesianEnergy.FiniteLimit
open MHDFourCusp.Cauchy (TorusPeriodic)
open scoped ContDiff
variable {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {i : Family} {b : PencilBounds} {e : Eigen} {n : ℕ}
  {β ε ρ W τ x D : ℝ} {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {T Y : Angles → ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

open General.Entry.Sample (Site radiusSet)
open PressureWord.Top.Joint.Fiber.Wave.Signed (Oriented oriented_compact)

theorem oriented_site {d : PlaneBounds} {B J R : ℝ} (s : Site d i B J R) (M : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ b : fields, b ∈ s.patch →
      Oriented i (s.e.scaled (gauge i b)) (background b) M ε := by
  have good (U) (h : U ∈ Metric.closedBall s.u s.r) :
      s.e.Magnetosonic i U 1 ∧ U ∈ oblique := by
    have here : (U,0) ∈ radiusSet s.u s.r := by
      rw [radiusSet,Metric.mem_closedBall,Prod.dist_eq,dist_self,max_le_iff]
      exact ⟨h,s.lens.pos.le⟩
    exact ⟨s.lens.plane U h,(s.lens.live _ here).2.2⟩
  filter_upwards [oriented_compact i M (isCompact_closedBall s.u s.r) good] with ε ready b hb
  have sub : dist (background b) s.u < s.r/4 := hb.1
  exact ready _ (Metric.mem_closedBall.mpr (by linarith [s.lens.pos])) _

/-- Finiteness gives uniform constants, including a uniform positive lower
bound for every width and every lower amplitude estimate. -/
def IncomingChoice (C : Set (PencilBounds × IncomingBounds)) (a : FamilyBounds β)
    (n : ℕ) (ε : ℝ) : Prop :=
  ∀ i, ∃ c, (a.data i,c) ∈ C ∧ IncomingReady i (a.data i) c n ε ∧
    Oriented i (a.branch i) (background β) (a.data i).M ε

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.oriented_site
