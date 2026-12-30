import MHDFourCusp.TiltedPrimalPaidPrice

/-! Exchange a subcritical spacing exponent for amplitude on the
entrance window, retaining all unused powers for time integration. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product

theorem entrance_amplitude_window {m ε R β γ C S : ℝ} (n k : ℕ)
    (hm : 0 < m) (he : 0 < ε) (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hcap : m ≤ R * ε^50) (hβ : β ≤ γ)
    (hpow : (50:ℝ) * (γ-β) = (n:ℝ) + (k:ℝ)) :
    C / ε^n * m^(-β) * S^2 ≤ C * R^(γ-β) * ε^k * m^(-γ) * S^2 := by
  have hp : (ε^50) ^ (γ-β) = ε^n * ε^k := by
    rw [← Real.rpow_natCast,← Real.rpow_mul he.le]
    change ε ^ ((50:ℝ) * (γ-β)) = _
    rw [hpow,Real.rpow_add he,Real.rpow_natCast,Real.rpow_natCast]
  have hs := Real.rpow_le_rpow hm.le hcap (sub_nonneg.mpr hβ)
  rw [Real.mul_rpow hR (pow_nonneg he.le _),hp] at hs
  have heq : m^(-β) = m^(γ-β) * m^(-γ) := by
    rw [← Real.rpow_add hm]
    congr 1
    ring
  rw [heq]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg S)
  calc
    _ ≤ C / ε^n * ((R^(γ-β) * (ε^n * ε^k)) * m^(-γ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hm.le _))
        (div_nonneg hC (pow_nonneg he.le _))
    _ = _ := by field_simp; ring

theorem primal_amplitude_window {m ε H C S : ℝ}
    (hm : 0 < m) (he : 0 < ε) (hH : 0 ≤ H) (hc : 0 ≤ C)
    (hcap : m ≤ 2 * H * ε^50) :
    C / ε * m^(-(1:ℝ)/2) * S^2 ≤ C * (2*H)^((2:ℝ)/5) * ε^19 * m^(-(9:ℝ)/10) * S^2 := by
  have hh := entrance_amplitude_window (S:=S) (R:=2*H) (β:=(1:ℝ)/2) (γ:=(9:ℝ)/10) 1 19
    hm he (by positivity) hc hcap (by norm_num) (by norm_num)
  rwa [pow_one,show (9:ℝ)/10 - 1/2 = 2/5 by norm_num,← neg_div,← neg_div] at hh

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
