import MHDFourCusp.TiltedWordPool

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product

/-- Translate the two tested norms to the fine and adjusted rough
square weights. In the latter, the explicit spacing is part of the
density being estimated, not an extra estimate on the raw row. -/
theorem tilted_square_weights {m J p F R A B : ℝ}
    (hm : 0 < m) (hJ : 0 ≤ J) (hF : 0 ≤ F) (hR : 0 ≤ R)
    (hf : m ^ (p + 3/10) * F ≤ A)
    (hr : m ^ (p + 3/10) * (Real.sqrt J * R) ≤ B) :
    m ^ (2*p + 3/5) * F^2 ≤ A^2 ∧
      m ^ (2*p + 8/5) * (J * R^2) ≤ m * B^2 := by
  have hfe := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_pos_of_pos hm _).le hF) hf 2
  have hre := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_pos_of_pos hm _).le
      (mul_nonneg (Real.sqrt_nonneg _) hR)) hr 2
  have he : (m ^ (p + 3/10))^2 = m ^ (2*p + 3/5) := by
    rw [sq_weight hm.le]
    congr 1
    ring
  rw [mul_pow, he] at hfe
  rw [mul_pow, he, mul_pow, Real.sq_sqrt hJ] at hre
  constructor
  · exact hfe
  · calc
      m ^ (2*p + 8/5) * (J * R^2) = m * (m ^ (2*p + 3/5) * (J * R^2)) := by
        rw [show 2*p + 8/5 = 1 + (2*p + 3/5) by ring, Real.rpow_add hm, Real.rpow_one]
        ring
      _ ≤ m * B^2 := mul_le_mul_of_nonneg_left hre hm.le

end MHDFourCusp.MHD.PressureWord.Recovery.Product
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.tilted_square_weights
