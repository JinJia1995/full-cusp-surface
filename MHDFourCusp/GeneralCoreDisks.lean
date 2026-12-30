import MHDFourCusp.GeneralCorePrices

/-!
# Fixed physical disks for all sufficiently late terms of the same approximation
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

def IncomingDisks (u : ∀ j, Development (Cauchy.problem S (g₁ j))) (β ρ t₀ X t r : ℝ)
    (T Z : Angles → ℝ) :=
  ∀ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ v ≤ t, ∀ a > (0:ℝ), ∀ p : Point,
    |axis p-X| < r/4 → δ ≤ gap T Z v (axis p) (FullAtlas.transverse p) →
    ∀ᶠ j in along, ∀ z : Point, t₀ < clock z → clock z ≤ v-a →
      ‖spaceProj 2 z-spaceProj 2 p‖ ≤ reach r δ → WordBounds (u j) β ρ H z

theorem off_disks (price : OffEstimates u β ρ t₀ r A Y)
    (hR : 0 < r) (first : ∀ y, t ≤ T y) (close : ∀ y, |Z y-X| ≤ r/4)
    (tm : ∀ j y z, |A j y-A j z| ≤ ‖y-z‖) (pos : ∀ j y z, |Y j y-Y j z| ≤ ‖y-z‖)
    (times : ∀ y, Tendsto (fun j => A j y) along (𝓝 (T y)))
    (positions : ∀ y, Tendsto (fun j => Y j y) along (𝓝 (Z y))) :
    IncomingDisks u β ρ t₀ X t r T Z := by
  intro δ hδ
  obtain ⟨H,hH,useWords⟩ := price (δ/2) (half_pos hδ)
  refine ⟨H,hH,?_⟩
  intro v hv a ha p core away
  have off := Cauchy.FirstLimit.off (fun y => hv.trans (first y)) tm pos times positions
    hR hδ ha (FullAtlas.transverse p) (close _) core away
  filter_upwards [off] with j regular z lower upper inside
  rw [← dist_eq_norm] at inside
  have dx : |axis z-axis p| ≤ reach r δ := by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (spaceProj 2 z) (spaceProj 2 p) 0).trans inside
  have dy : ‖FullAtlas.transverse z-FullAtlas.transverse p‖ ≤ reach r δ := by
    rw [← dist_eq_norm]
    exact (dist_pi_le_iff (reach_pos hR hδ).le).mpr fun l =>
      (dist_le_pi_dist (spaceProj 2 z) (spaceProj 2 p) l.succ).trans inside
  obtain ⟨before,sep,near⟩ := regular (clock z) (axis z) (FullAtlas.transverse z) upper dx dy
  have bound := useWords j _ _ _ lower before sep near
  change WordBounds (u j) β ρ H
    (event (time 2 z) (Cartesian.longitudinal 2 z) (FullAtlas.transverse z)) at bound
  rwa [event_coordinates] at bound

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.off_disks
