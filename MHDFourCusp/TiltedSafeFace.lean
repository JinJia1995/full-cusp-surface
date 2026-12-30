import MHDFourCusp.TiltedSafeRegion
import MHDFourCusp.TiltedContactFace

/-!
# State values and regularity on the whole open subgraph

Every point not already on the comparison region lies in one of the
physical subcolumns, strictly after entry. There is no estimate of a
derivative pulled back from an unrelated solution.
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.Cauchy.CuspRoof
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof)
open scoped ContDiff

variable {B : ℝ → ℝ} {w τ : Family → ℝ} {S X : SurfaceData}
    {U : PlaneRays.Profile} {N q p : ℕ} {ε F η : ℝ} {ξ : MHD.PressureEnergy.Space → MHD.State}
    {u : Development (perturbedProblem ε ξ)}

theorem below_values (he : 0 < ε) (pos : ∀ i y, 0 < S i y) (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → B x = τ i) (inj : Function.Injective τ)
    (arr : Arrival N q F p B U u)
    (old : MapsTo u.sol (openRoof (RegularCost.lowered B (ε^50/2))) (Metric.closedBall MHD.rest η))
    (new : ∀ i x y, |x-X i y| < w i → ∀ t, τ i-ε^50 < t → t < τ i-ε^50+S i y →
      u.sol (event t x y) ∈ Metric.closedBall MHD.rest η ∧ ContDiffAt ℝ ∞ u.sol (event t x y)) :
    ∀ z ∈ under (roof B (ε^50) w S X), u.sol z ∈ Metric.closedBall MHD.rest η ∧
      (0 < time 2 z → ContDiffAt ℝ ∞ u.sol z) := by
  intro z hz
  let y := transverse z
  let x := longitudinal 2 z
  have hh := pow_pos he 50
  have ht : time 2 z < roof B (ε^50) w S X x y := hz.2
  rcases lt_or_ge (time 2 z) (B x-ε^50/2) with before|after
  · have mem : z ∈ openRoof (RegularCost.lowered B (ε^50/2)) := ⟨hz.1,before⟩
    exact ⟨old mem,arr.regular z mem⟩
  have near : ∃ i, |x-X i y| < w i := by
    by_contra! far
    rw [away wide far] at ht
    linarith only [hh,ht,after]
  obtain ⟨i,hi⟩ := near
  have started : τ i-ε^50 < time 2 z := by
    rw [flat i x y hi] at after
    linarith only [hh,after]
  have early : time 2 z < τ i-ε^50 + S i y := by
    have bound := mul_le_mul_of_nonneg_left (peak_bounds ((x-X i y)/w i)).2 (add_pos hh (pos i y)).le
    rw [inside wide hi (fun j => flat j x y) inj] at ht
    linarith only [ht,bound]
  have get := new i x y hi _ started early
  dsimp only [x,y] at get
  rw [event_coordinates] at get
  exact ⟨get.1,fun _ => get.2⟩

end MHDFourCusp.Cauchy.CuspRoof
end
#print axioms MHDFourCusp.Cauchy.CuspRoof.below_values
