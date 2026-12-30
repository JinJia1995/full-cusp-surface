import MHDFourCusp.TiltedActualArray
import MHDFourCusp.TiltedMetricSquares

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem arrayColumnDerivative_le (A D : X →L[ℝ] Y) (a b : Fin 2 → ℝ)
    (u : X) (v : Fin 2 → X) (l dl : ℝ) {M : ℝ}
    (hu : ‖u‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖l • arrayChange A D a b u v + dl • arrayValue A a u v‖ ≤
      |l| * ((1 + ∑ i, |a i|) * (‖D‖ * M) + (∑ i, |b i|) * (‖A‖ * M)) +
        |dl| * ((1 + ∑ i, |a i|) * (‖A‖ * M)) := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs l, Real.norm_eq_abs dl]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (arrayChange_le A D a b u v hu hv) (abs_nonneg l))
    (mul_le_mul_of_nonneg_left (arrayValue_le A a u v hu hv) (abs_nonneg dl))

/-- The fine state block is differentiated before the fixed linear test is applied. -/
theorem fine_state_test_sqrt {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (P : X →L[ℝ] T) (u v : X) {J dJ H F G : ℝ}
    (hJ : 0 ≤ J) (hJ1 : J ≤ 1)
    (hdJ : |dJ| ≤ H * Real.sqrt J) (hu : ‖u‖ ≤ F) (hv : ‖v‖ ≤ G) :
    ‖P (dJ • u + J • v)‖ ≤ ‖P‖ * ((H * F + G) * Real.sqrt J) := by
  have hF : 0 ≤ F := (norm_nonneg u).trans hu
  have hG : 0 ≤ G := (norm_nonneg v).trans hv
  have hs : J ≤ Real.sqrt J := by
    have hh := Real.sq_sqrt hJ
    have hn := Real.sqrt_nonneg J
    nlinarith [mul_nonneg hn (sub_nonneg.2 (show Real.sqrt J ≤ 1 by
      nlinarith [sq_nonneg (Real.sqrt J - 1)]))]
  apply (P.le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg P)
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs dJ, Real.norm_eq_abs J, abs_of_nonneg hJ]
  calc
    |dJ| * ‖u‖ + J * ‖v‖ ≤ |dJ| * F + J * G :=
      add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg dJ)) (mul_le_mul_of_nonneg_left hv hJ)
    _ ≤ (H * Real.sqrt J) * F + Real.sqrt J * G :=
      add_le_add (mul_le_mul_of_nonneg_right hdJ hF) (mul_le_mul_of_nonneg_right hs hG)
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
