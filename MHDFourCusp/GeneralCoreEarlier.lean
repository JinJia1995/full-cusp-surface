import MHDFourCusp.GeneralCoreBase
import MHDFourCusp.GeneralCoreDisks

/-!
# Local convergence strictly below the least time without a time extension
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullBoundary (Problem Development Greatest)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (Budget PencilBounds MeasuredPencil coreWidth coreWidth_pos)
open CartesianEnergy.FiniteLimit (along)
open Cartesian (time spaceProj)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Eigen label)
open Cauchy.FirstLimit (gap reach reach_pos ledge)
open scoped ContDiff
variable {β ε ρ X τ₀ t₀ r t W₁ D₀ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {G : ℝ → ℝ} {i : Family} {e : Eigen} {b : PencilBounds} {m : ℕ}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {A Y : ℕ → Angles → ℝ} {T Z : Angles → ℝ}

theorem IncomingDisks.earlier (all : IncomingDisks u β ρ t₀ X t r T Z)
    (hr : 0 < r) (first : ∀ y, t ≤ T y) {p : Point} (core : |axis p-X| < r/4)
    (lower : t₀ < clock p) (before : clock p < t) :
    DiskPatch 5 u β (ρ/2) p := by
  let D := (t-clock p)/4
  have hD : 0 < D := div_pos (sub_pos.mpr before) (by norm_num)
  obtain ⟨B,hB,bound⟩ := all D hD
  have sep : D ≤ gap T Z (t-D) (axis p) (FullAtlas.transverse p) := by
    unfold gap
    exact le_add_of_le_of_nonneg (by linarith only [first (FullAtlas.transverse p)]) (abs_nonneg _)
  have earlier := bound (t-D) (sub_le_self _ hD.le) D hD p core sep
  have high : clock p < t-D-D := by dsimp [D]; linarith only [before]
  have nb : ∀ᶠ z in 𝓝 p, clock z ∈ Ioo t₀ (t-D-D) ∧
      ‖spaceProj 2 z-spaceProj 2 p‖ < reach r D :=
    (clock.continuous.continuousAt.eventually (Ioo_mem_nhds lower high)).and
      (((spaceProj 2).continuous.continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (show ‖spaceProj 2 p-spaceProj 2 p‖ < reach r D by
          rw [sub_self,norm_zero]; exact reach_pos hr hD)))
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp nb
  refine ⟨δ,hδ,B,hB,?_⟩
  filter_upwards [earlier] with j reg z hz
  obtain ⟨⟨lo,up⟩,hx⟩ := near hz
  obtain ⟨mem,smooth,val,jets⟩ := reg z lo up.le hx.le
  have hsmall : dist ((u j).sol z) (background β) < ρ/2/2 := val.trans_le (min_le_left _ _)
  have pos := dist_nonneg.trans_lt hsmall
  exact ⟨mem,smooth,Metric.mem_closedBall.mpr (by linarith only [hsmall,pos]),
    fun α n => jets α (by omega)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.IncomingDisks.earlier
