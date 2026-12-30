import MHDFourCusp.EntranceTimeInterceptAmplitude

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen Axis)

def sideProbe (k : Axis) : Axis → ℝ := Pi.single k (-1)

theorem side_fine_time_difference
    (e : Eigen) (z : Q) (k : Axis) (w : Q) :
    fine (operator e z (Pi.single (sideIndex k) w)) =
      actualTimeFine e z 1 (sideProbe k) w - actualTimeFine e z 1 0 w := by
  classical
  have hsum : (∑ j : Axis, sideProbe k j • operator e z (Pi.single (sideIndex j) w)) =
      -operator e z (Pi.single (sideIndex k) w) := by
    rw [Finset.sum_eq_single k]
    · simp [sideProbe, Pi.single_apply]
    · intro j hj hjk
      simp [sideProbe, Pi.single_apply, hjk]
    · simp
  simp only [actualTimeFine,tiltedColumn,hsum,inv_one,one_smul,Pi.zero_apply,
    zero_smul,Finset.sum_const_zero,sub_zero,sub_neg_eq_add,map_add,add_sub_cancel_left]

/-- A pure transverse input has an affine fine row. At zero
spacing its fine output depends only on the geometric slots. -/
theorem side_fine_affine
    (e : Eigen) (z : Q) (k : Axis) (w : Q) :
    fine (operator e z (Pi.single (sideIndex k) w)) =
      z.2.1.1 • (actualTimeSlope e z 1 (sideProbe k) w - actualTimeSlope e z 1 0 w) +
        fine (operator e (atSpacing z 0) (Pi.single (sideIndex k) (interceptGeometry w))) := by
  rw [side_fine_time_difference e z k w,
    actual_time_fine_affine e z 1 (sideProbe k) w,actual_time_fine_affine e z 1 0 w,
    side_fine_time_difference e (atSpacing z 0) k (interceptGeometry w)]
  rw [intercept_value_geometry e z 1 (sideProbe k) w,intercept_value_geometry e z 1 0 w]
  rw [smul_sub]
  abel

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.side_fine_affine
