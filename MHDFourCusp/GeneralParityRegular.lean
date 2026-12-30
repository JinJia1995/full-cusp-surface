import MHDFourCusp.GeneralParityInversion
import MHDFourCusp.GeneralSlabMaximal

/-!
# Reflection as a competing classical development on a full slab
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

/-- Invariance of the initial data includes both periodic variables. -/
def SymmetricDatum (g : Cauchy.Datum) : Prop :=
  ∀ x y, reverseState (g (-x) (-y)) = g x y

theorem regular (sym : SymmetricDatum g)
    (inside : under (fun _ _ => t) ⊆ u.dom) (phys : Slab.Physical u) :
    Regular (Metric.ball (background b) r) g (fun _ _ => t) (reflected u.sol) := by
  have sub (q) (hq : q ∈ under (fun _ _ => t)) : invert q ∈ u.dom := inside hq
  refine ⟨fun q hq => safe (u.safe (sub q hq)),?_,?_,?_,?_⟩
  · intro x y
    change reverseState (u.sol (invert (event 0 x y))) = _
    rw [invert_event,u.trace _ (time_event _ _ _),Cauchy.initial_value]
    exact sym x y
  · intro j q hq
    have h : invert (shift j q) ∈ u.dom :=
      inside ⟨by rw [invert_time,Cauchy.shift_time]; exact hq.1, by
        change time 2 (invert _) < t
        rw [invert_time,Cauchy.shift_time]
        exact hq.2⟩
    have hs : u.sol (shift j (invert (shift j q))) = u.sol (invert (shift j q)) :=
      u.shift j _ h
    rw [invert_period] at hs
    exact congrArg reverseState hs.symm
  · intro q hq
    have maps : MapsTo invert (FullBoundary.world 2) (FullBoundary.world 2) := fun _ h => h
    exact reverseState.contDiff.contDiffAt.comp_contDiffWithinAt q
      ((u.smooth _ (sub q hq)).comp q invert.contDiff.contDiffWithinAt maps)
  · intro q hq hpos
    obtain ⟨sm,_,_,hs,_⟩ := (phys _ (sub q hq)).2 hpos
    have diff := sm.differentiableAt le_rfl
    rw [reflected_derivative diff,invert_dt,reflected_spatial diff]
    exact equations _ _ _ hs

theorem reflected_eq (sym : SymmetricDatum g)
    (hood : Neighborhood (Metric.ball (background b) r)) (ht : 0 < t)
    (inside : under (fun _ _ => t) ⊆ u.dom) (phys : Slab.Physical u)
    (great : Greatest u) :
    EqOn u.sol (reflected u.sol) (under (fun _ _ => t)) :=
  (great ((regular sym inside phys).development hood (Admissible.flat ht))).2

end MHDFourCusp.MHD.General.Parity
end
#print axioms MHDFourCusp.MHD.General.Parity.regular
#print axioms MHDFourCusp.MHD.General.Parity.reflected_eq
