import MHDFourCusp.GeneralParityRegular
import MHDFourCusp.GeneralRoofProjection
import MHDFourCusp.GeneralEntranceGauge

/-!
# The opposite pressure pole at a reflected point of the first slice
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Parity
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullAtlas (event)
open FullCover (Angles)
open Divergence (Point Field dt dx spatial)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1100
open Cartesian (time e)
open FullAtlas (time_event)
open MHDFourCusp.Cauchy (under shift Regular Admissible Neighborhood)
variable {b r t : ℝ} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem (Metric.ball (background b) r) g)}
open PressureRows (D db)
open CartesianEnergy.FiniteLimit (exclusion_of_pole)
variable {y : Angles} {X s ε : ℝ} {i j : Family}

theorem derivative (same : EqOn u.sol (reflected u.sol) (under (fun _ _ => t)))
    (inside : under (fun _ _ => t) ⊆ u.dom) (phys : Slab.Physical u)
    (hs : s ∈ Ioo 0 t) (X : ℝ) (y : Angles) :
    D db u.sol (event s X y) = -reverseState (D db u.sol (event s (-X) (-y))) := by
  let q := event s X y
  have pos : 0 < time 2 q := by rw [show time 2 q = s from time_event _ _ _]; exact hs.1
  have pre : time 2 q < t := by rw [show time 2 q = s from time_event _ _ _]; exact hs.2
  have near : u.sol =ᶠ[𝓝 q] reflected u.sol := by
    filter_upwards [(time 2).continuous.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds pos pre)] with a ha
    exact same (show a ∈ under (fun _ _ => t) from ⟨ha.1.le,ha.2⟩)
  have mem : invert q ∈ u.dom := inside ⟨pos.le,pre⟩
  have diff := ((phys _ mem).2 pos).1.differentiableAt le_rfl
  change fderiv ℝ u.sol q (dx 0) = _
  rw [near.fderiv_eq,reflected_derivative diff,invert_dx,map_neg,map_neg]
  dsimp only [q]
  rw [invert_event]
  rfl

theorem opposite_pole (same : EqOn u.sol (reflected u.sol) (under (fun _ _ => t)))
    (inside : under (fun _ _ => t) ⊆ u.dom) (phys : Slab.Physical u) (ht : 0 < t)
    {d : ℝ} (pole : Tendsto (fun s => Pressure.row d (D db u.sol (event s X y))) (𝓝[<] t) atTop) :
    event t (-X) (-y) ∉ u.dom ∧
    Tendsto (fun s => (-Pressure.row d) (D db u.sol (event s (-X) (-y)))) (𝓝[<] t) atTop := by
  have opp : Tendsto (fun s => (-Pressure.row d) (D db u.sol (event s (-X) (-y))))
      (𝓝[<] t) atTop := by
    refine pole.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ht] with s hs
    rw [derivative same inside phys hs X y,map_neg]
    rfl
  have all (s) (h : s ∈ Ico 0 t) : event s (-X) (-y) ∈ u.dom := by
    apply inside
    change time 2 _ ∈ Ico 0 t
    rwa [time_event]
  exact ⟨(exclusion_of_pole ht all opp).2.1,opp⟩

end MHDFourCusp.MHD.General.Parity
end
#print axioms MHDFourCusp.MHD.General.Parity.derivative
#print axioms MHDFourCusp.MHD.General.Parity.opposite_pole
