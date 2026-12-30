import MHDFourCusp.PressureMultiplier

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureEnergy

/-- The exact slope Rayleigh quotient bounds the scalar transport speed
without paying for the normalization of the eigenvector. -/
theorem slope_rayleigh_bound {u r rK : State} {K : Slope} {Λ d : ℝ} {i : Fin 2}
    (hu : u ∈ Ω) (hr : r ≠ 0)
    (hR : normal u K Λ r = 0)
    (hk : normal u K Λ rK = symbol i.succ u r + d • r)
    (hAxis : |u (v i.succ)| + ConeSpeed.speed u ≤ 7/4) :
    |d| ≤ (7/4 : ℝ) := by
  have hpos := metric_pos hu r hr
  have hp : metric u (symbol i.succ u r) r + d * metric u r r = 0 := by
    calc
      _ = metric u (symbol i.succ u r + d • r) r := by
        simp only [map_add,map_smul,ContinuousLinearMap.add_apply,
          ContinuousLinearMap.smul_apply,smul_eq_mul]
      _ = metric u (normal u K Λ rK) r := by rw [hk]
      _ = 0 := by rw [normal_adj hu,hR,map_zero]
  have he : d * metric u r r = -metric u (symbol i.succ u r) r := by linarith only [hp]
  apply (mul_le_mul_right hpos).mp
  calc
    |d| * metric u r r = |d * metric u r r| := by rw [abs_mul,abs_of_nonneg hpos.le]
    _ = |metric u (symbol i.succ u r) r| := by rw [he,abs_neg]
    _ ≤ (7/4 : ℝ) * metric u r r :=
      (ConeSpeed.symbol_bound i.succ hu r).trans (mul_le_mul_of_nonneg_right hAxis hpos.le)

end MHDFourCusp.MHD.PressureEnergy

#print axioms MHDFourCusp.MHD.PressureEnergy.slope_rayleigh_bound
