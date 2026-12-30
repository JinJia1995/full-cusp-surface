import MHDFourCusp.CollarRoofCompare
import MHDFourCusp.RegularArrival

/-! The old classical roof has the same fixed propagation neighborhood
as the local patch. The bound at time zero follows by continuity, not
by extending an interior derivative identity to the trace. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD Regional RegularCost Set Filter Topology
open scoped ContDiff
variable {ε F B m L K : ℝ} {N q p n : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
  {τ x : Family → ℝ} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)}

theorem Arrival.old_roof_ball (arr : Arrival N q F p T U u)
    (ref : RegularCost.Reference N ε B m L n T U τ x)
    (he : 0 < ε) (hN : 3 ≤ N) (hsmall : ε^q/2+L*ε ≤ K) :
    MapsTo u.sol (openRoof (lowered T (ε^50/2))) (Metric.closedBall rest K) := by
  let R := lowered T (ε^50/2)
  have positive (z : Cartesian.Space 2) (hz : z ∈ openRoof R) (ht : 0 < clock z) :
      u.sol z ∈ Metric.closedBall rest K := by
    have hb := arr.small z hz ht 0 (by simpa using hN) (fun _ => 0)
    rw [spaceJet_zero,Pi.sub_apply] at hb
    have hState := ref.state (planeProj z)
      (interior_point he (show PlaneFlow.Below (lowered T (ε^50/2)) (planeProj z) from hz))
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (planeLift U z) _).trans ((add_le_add hb hState).trans hsmall)
  intro z hz
  by_cases ht : 0 < clock z
  · exact positive z hz ht
  have hz0 : time 2 z = 0 := le_antisymm (le_of_not_gt ht) hz.1
  have hzR : 0 < R (Cartesian.longitudinal 2 z) := by
    have h := hz.2
    change time 2 z < R (Cartesian.longitudinal 2 z) at h
    rwa [hz0] at h
  have htend : Tendsto (vertical z) (𝓝[>] (0:ℝ)) (𝓝[world 2] z) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_,?_⟩
    · have hc := (continuous_vertical z).continuousAt (x := (0:ℝ))
      have heq : vertical z 0 = z := by rw [← hz0,vertical_self]
      have hct := hc.tendsto
      rw [heq] at hct
      exact hct.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hzR] with t ht
      change 0 ≤ time 2 (vertical z t)
      rw [time_vertical]
      exact ht.1.le
  apply Metric.isClosed_closedBall.mem_of_tendsto
    ((u.smooth z (arr.inside hz)).continuousWithinAt.tendsto.comp htend)
  filter_upwards [Ioo_mem_nhdsGT hzR] with t ht
  apply positive
  · change 0 ≤ time 2 (vertical z t) ∧ time 2 (vertical z t) < R (Cartesian.longitudinal 2 (vertical z t))
    simpa only [vertical,time_event,long_event] using ⟨ht.1.le,ht.2⟩
  · change 0 < time 2 (vertical z t)
    rw [time_vertical]
    exact ht.1

end MHDFourCusp.MHD.CartesianEnergy

#print axioms MHDFourCusp.MHD.CartesianEnergy.Arrival.old_roof_ball
