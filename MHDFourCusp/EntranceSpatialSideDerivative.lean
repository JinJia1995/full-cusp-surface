import MHDFourCusp.EntranceSideFineAffine
import MHDFourCusp.EntranceOffTimeSplit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen Axis)
open scoped ContDiff

def sideSlopeOp (e : Eigen) (k : Axis) (z : Q) : Q →L[ℝ] Block :=
  slopeOp e (z,1,sideProbe k) - slopeOp e (z,1,0)

def sideInterceptOp (e : Eigen) (k : Axis) (z : Q) : Q →L[ℝ] Block :=
  interceptOp e (z,1,sideProbe k) - interceptOp e (z,1,0)

theorem sideSlopeOp_smooth (e : Eigen) (k : Axis) (z : Q) (hr : (symbols e).RegularAt z) :
    ContDiffAt ℝ ∞ (sideSlopeOp e k) z := by
  have h (a : Axis → ℝ) : ContDiffAt ℝ ∞ (fun u : Q => (u, (1 : ℝ), a)) z :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((slopeOp_smooth e (z,1,sideProbe k) hr one_ne_zero).comp z (h _)).sub
    ((slopeOp_smooth e (z,1,0) hr one_ne_zero).comp z (h _))

theorem sideInterceptOp_smooth (e : Eigen) (k : Axis) (z : Q) (hr : (symbols e).RegularAt z) :
    ContDiffAt ℝ ∞ (sideInterceptOp e k) z := by
  have h (a : Axis → ℝ) : ContDiffAt ℝ ∞ (fun u : Q => (u, (1 : ℝ), a)) z :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((interceptOp_smooth e (z,1,sideProbe k) hr one_ne_zero).comp z (h _)).sub
    ((interceptOp_smooth e (z,1,0) hr one_ne_zero).comp z (h _))

theorem side_fine_operator_value (e : Eigen) (k : Axis) (z w : Q) :
    fine (operator e z (Pi.single (sideIndex k) w)) =
      z.2.1.1 • sideSlopeOp e k z w + sideInterceptOp e k z (interceptGeometry w) := by
  rw [side_fine_affine,side_fine_time_difference e (atSpacing z 0) k (interceptGeometry w)]
  simp only [sideSlopeOp,sideInterceptOp,ContinuousLinearMap.sub_apply,slopeOp_value,
    timeSlope_fine,interceptOp_value]

/-- The derivative of a transverse input has a spacing hit, a
spacing-multiplied slope hit, and a geometry-only intercept hit. -/
theorem side_fine_direction_split (e : Eigen) (k : Axis) (z : Point → Q)
    (x : Point) (i : Index) (w : Q)
    (hz : ContDiffAt ℝ ∞ z x) (hr : (symbols e).RegularAt (z x)) :
    let P := operator e ∘ z
    let J := fun y => (z y).2.1.1
    let C := sideSlopeOp e k ∘ z
    let B := sideInterceptOp e k ∘ z
    fine (step i P x (Pi.single (sideIndex k) w)) =
      step i J x • C x w + J x • step i C x w +
        step i B x (interceptGeometry w) := by
  intro P J C B
  let L := fun r : ℝ => x + r • Cartesian.e i
  have hL : HasDerivAt L (Cartesian.e i) 0 := by
    simpa only [L,one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const (Cartesian.e i)).const_add x)
  have hL0 : L 0 = x := by simp [L]
  have along {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (f : Point → G) (hf : DifferentiableAt ℝ f x) :
      HasDerivAt (f ∘ L) (step i f x) 0 := by
    have hd : HasFDerivAt f (fderiv ℝ f x) (L 0) := by simpa only [hL0] using hf.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hL
  have hP := (op_smooth hr).comp x hz
  have hJ : ContDiffAt ℝ ∞ J x := hz.snd.fst.fst
  have hC := (sideSlopeOp_smooth e k (z x) hr).comp x hz
  have hB := (sideInterceptOp_smooth e k (z x) hr).comp x hz
  let w' : Grad Q := Pi.single (sideIndex k) w
  let H := fine.comp (ContinuousLinearMap.apply ℝ Rows w')
  let T := ContinuousLinearMap.apply ℝ Block w
  let U := ContinuousLinearMap.apply ℝ Block (interceptGeometry w)
  have hphys := H.hasFDerivAt.comp_hasDerivAt 0 (along P (hP.differentiableAt (by simp)))
  have hJ' := along J (hJ.differentiableAt (by simp))
  have hC' := T.hasFDerivAt.comp_hasDerivAt 0 (along C (hC.differentiableAt (by simp)))
  have hB' := U.hasFDerivAt.comp_hasDerivAt 0 (along B (hB.differentiableAt (by simp)))
  have hnorm := (hJ'.smul hC').add hB'
  have hh := hphys.congr_of_eventuallyEq (Filter.Eventually.of_forall
    fun r => (side_fine_operator_value e k (z (L r)) w).symm)
  have he := hh.unique hnorm
  rw [add_comm (step i J x • C x w) (J x • step i C x w)]
  simpa only [Function.comp_apply,hL0,H,T,U,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply] using he

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.side_fine_direction_split
