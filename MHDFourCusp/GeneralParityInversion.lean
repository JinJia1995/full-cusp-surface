import MHDFourCusp.GeneralParityState

/-!
# Spatial inversion fixes time and reverses the three spatial derivatives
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

/-- Time is unchanged and all three spatial coordinates reverse. -/
def invert : Point →L[ℝ] Point :=
  ContinuousLinearMap.pi fun
    | none => time 2
    | some i => -ContinuousLinearMap.proj (some i)

@[simp] theorem invert_time (q : Point) : time 2 (invert q) = time 2 q := rfl
@[simp] theorem invert_space (q : Point) (i : Fin 3) : invert q (some i) = -q (some i) := rfl

theorem invert_event (t x : ℝ) (y : Angles) :
    invert (event t x y) = event t (-x) (-y) := by
  conv_lhs => rw [← FullAtlas.event_coordinates (invert _)]
  rw [invert_time, time_event]
  have ex (q : Point) : Cartesian.longitudinal 2 (invert q) = -Cartesian.longitudinal 2 q := rfl
  have ey (q : Point) : FullAtlas.transverse (invert q) = -FullAtlas.transverse q := rfl
  rw [ex,ey,FullAtlas.long_event,FullAtlas.transverse_event]

theorem invert_dt : invert dt = dt := by
  funext i
  cases i with
  | none => rfl
  | some j => simp [dt,e]

theorem invert_dx (j : Fin 3) : invert (dx j) = -dx j := by
  funext i
  cases i with
  | none => change dx j none = -(dx j none); simp [dx,e]
  | some k => rfl

theorem invert_period (j : Fin 2) (q : Point) : shift j (invert (shift j q)) = invert q := by
  change invert (q + (2*Real.pi) • dx j.succ) + (2*Real.pi) • dx j.succ = _
  rw [map_add,map_smul,invert_dx,smul_neg,add_assoc,neg_add_cancel,add_zero]

def reflected (U : Field) : Field := reverseState ∘ U ∘ invert

theorem reflected_derivative {U : Field} {q : Point} (diff : DifferentiableAt ℝ U (invert q))
    (h : Point) :
    fderiv ℝ (reflected U) q h = reverseState (fderiv ℝ U (invert q) (invert h)) := by
  exact DFunLike.congr_fun (reverseState.hasFDerivAt.comp q
    (diff.hasFDerivAt.comp q invert.hasFDerivAt)).fderiv h

theorem reflected_spatial {U : Field} {q : Point} (diff : DifferentiableAt ℝ U (invert q)) :
    spatial (reflected U) q = fun i => -reverseState (spatial U (invert q) i) := by
  funext i
  rw [spatial,reflected_derivative diff,invert_dx,map_neg,map_neg,spatial]

end MHDFourCusp.MHD.General.Parity
end
#print axioms MHDFourCusp.MHD.General.Parity.invert_event
#print axioms MHDFourCusp.MHD.General.Parity.invert_dt
#print axioms MHDFourCusp.MHD.General.Parity.invert_dx
#print axioms MHDFourCusp.MHD.General.Parity.invert_period
#print axioms MHDFourCusp.MHD.General.Parity.reflected_derivative
#print axioms MHDFourCusp.MHD.General.Parity.reflected_spatial
