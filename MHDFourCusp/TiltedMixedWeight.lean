import MHDFourCusp.TiltedSignedCorrected

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureWord.Recovery.Product

/-- The two weak factors are multiplied at the same spacing J.
The side-replacement gain t is not spent before forming the pairing. -/
theorem weak_pair_shift {m J p t Z E U V : ℝ}
    (hm : 0 < m) (hmJ : m ≤ J) (hZ : 0 ≤ Z) (hE : 0 ≤ E)
    (hU : 0 ≤ U)
    (hz : m ^ p * (Real.sqrt J * Z) ≤ U)
    (he : m ^ (p-t) * (Real.sqrt J * E) ≤ V) :
    m ^ (2*p) * (Z*E) ≤ m ^ (t-1) * (U*V) := by
  have hprod := mul_le_mul hz he
    (mul_nonneg (Real.rpow_pos_of_pos hm _).le
      (mul_nonneg (Real.sqrt_nonneg _) hE)) hU
  have hp : m ^ (2*p-t) = m ^ p * m ^ (p-t) := by
    rw [← Real.rpow_add hm]
    congr 1 <;> ring
  have hmain : m ^ (2*p-t+1) * (Z*E) ≤ U*V := calc
    _ = (m ^ (2*p-t) * m) * (Z*E) := by
      rw [Real.rpow_add hm, Real.rpow_one]
    _ ≤ (m ^ (2*p-t) * J) * (Z*E) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmJ (Real.rpow_pos_of_pos hm _).le) (mul_nonneg hZ hE)
    _ = (m ^ p * m ^ (p-t) * (Real.sqrt J)^2) * (Z*E) := by
      rw [hp, Real.sq_sqrt (hm.le.trans hmJ)]
    _ = (m ^ p * (Real.sqrt J * Z)) * (m ^ (p-t) * (Real.sqrt J * E)) := by ring
    _ ≤ _ := hprod
  have hpow : m ^ (t-1) * m ^ (2*p-t+1) = m ^ (2*p) := by
    rw [← Real.rpow_add hm]
    congr 1 <;> ring
  calc
    _ = m ^ (t-1) * (m ^ (2*p-t+1) * (Z*E)) := (congrArg (fun h : ℝ => h * (Z*E)) hpow.symm).trans (mul_assoc _ _ _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain (Real.rpow_pos_of_pos hm _).le

end MHDFourCusp.MHD.PressureWord.Recovery.Product
