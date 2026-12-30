import MHDFourCusp.TiltedPulledDensity
import MHDFourCusp.TiltedFrozenRoughNorm

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open SmallFrozen (scaleCoeff)

theorem actual_tested_split (c : SmallFrozen.Coeff) (ε : ℝ) (he : ε ≠ 0) (f r : Rows) :
    let cε := scaleCoeff ε c
    let d := scaleRows ε 1 f + scaleRows 1 ε⁻¹ r
    frozenFineTest cε d = ε • frozenFineTest c f + frozenFineTest c r ∧
      frozenRoughTest cε d = ε • frozenRoughTest c f + frozenRoughTest c r := by
  dsimp only
  have h₁ : (1 : ℝ) * ε = ε := one_mul _
  have h₂ : ε⁻¹ * ε = 1 := inv_mul_cancel₀ he
  constructor
  · calc
      _ = frozenFineTest (scaleCoeff ε c) (scaleRows ε 1 f) +
          frozenFineTest (scaleCoeff ε c) (scaleRows 1 ε⁻¹ r) := by
        simp only [← frozenFineCLM_apply, map_add]
      _ = _ := by rw [row_frozen_fine_scale ε ε 1 h₁, row_frozen_fine_scale ε 1 ε⁻¹ h₂, one_smul]
  · calc
      _ = frozenRoughTest (scaleCoeff ε c) (scaleRows ε 1 f) +
          frozenRoughTest (scaleCoeff ε c) (scaleRows 1 ε⁻¹ r) := by
        simp only [← frozenRoughCLM_apply, map_add]
      _ = _ := by rw [row_frozen_rough_scale ε ε 1 h₁, row_frozen_rough_scale ε 1 ε⁻¹ h₂, one_smul]

/-- This combines the normalized tests before applying the physical metric.
The four norm bounds concern the very same frozen output rows. -/
theorem actual_tested_weighted (c : SmallFrozen.Coeff) (ε : ℝ) (f r : Rows)
    {w J S F R : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hw : 0 ≤ w)
    (hf0 : w * ‖frozenFineTest c f‖ ≤ F) (hf1 : w * ‖frozenFineTest c r‖ ≤ F)
    (hr0 : w * (Real.sqrt J * ‖frozenRoughTest c f‖) ≤ R)
    (hr1 : w * (Real.sqrt J * ‖frozenRoughTest c r‖) ≤ R)
    (hS : 2 * (F + R) ≤ S) :
    let d := scaleRows ε 1 f + scaleRows 1 ε⁻¹ r
    w * (‖frozenFineTest (scaleCoeff ε c) d‖ +
      Real.sqrt J * ‖frozenRoughTest (scaleCoeff ε c) d‖) ≤ S := by
  dsimp only
  obtain ⟨hfr,hrr⟩ := actual_tested_split c ε he.ne' f r
  dsimp only at hfr hrr
  rw [hfr, hrr, mul_add]
  have step (x y : TestBlock) {v U : ℝ} (hv : 0 ≤ v)
      (hx : v * ‖x‖ ≤ U) (hy : v * ‖y‖ ≤ U) :
      v * ‖ε • x + y‖ ≤ U + U := by
    have h : ‖ε • x‖ ≤ ‖x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he1 (norm_nonneg x)
    refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
      (add_le_add_right h _)) hv).trans ?_
    rw [mul_add]
    exact add_le_add hx hy
  have hF := step _ _ hw hf0 hf1
  have hR := step _ _ (mul_nonneg hw (Real.sqrt_nonneg J))
    (by simpa only [mul_assoc] using hr0) (by simpa only [mul_assoc] using hr1)
  rw [mul_assoc] at hR
  exact (add_le_add hF hR).trans (by linarith)

theorem actual_weighted_of_pools (c : SmallFrozen.Coeff) (ε : ℝ) (f r : Rows)
    {w J S C G X : ℝ} (he : 0 < ε) (he1 : ε ≤ 1) (hw : 0 ≤ w)
    (hJ : J ≤ 1) (hC : 0 ≤ C)
    (hG : w * G ≤ S) (hX : w * (Real.sqrt J * X) ≤ S)
    (hfg : ‖frozenFineTest c f‖ ≤ C * G)
    (hfr : ‖frozenFineTest c r‖ ≤ C * (Real.sqrt J * X))
    (hrg : ‖frozenRoughTest c f‖ ≤ C * G)
    (hrr : ‖frozenRoughTest c r‖ ≤ C * X) :
    let d := scaleRows ε 1 f + scaleRows 1 ε⁻¹ r
    w * (‖frozenFineTest (scaleCoeff ε c) d‖ +
      Real.sqrt J * ‖frozenRoughTest (scaleCoeff ε c) d‖) ≤ 4*C*S := by
  have hs : Real.sqrt J ≤ 1 := by simpa using Real.sqrt_le_sqrt hJ
  have hs0 := Real.sqrt_nonneg J
  have lift {z A : ℝ} (hz : z ≤ C*A) (hA : w*A ≤ S) : w*z ≤ C*S := by
    calc
      w*z ≤ w*(C*A) := mul_le_mul_of_nonneg_left hz hw
      _ = C*(w*A) := by ring
      _ ≤ C*S := mul_le_mul_of_nonneg_left hA hC
  have hr₀ : w * (Real.sqrt J * ‖frozenRoughTest c f‖) ≤ C*S := by
    apply (mul_le_mul_of_nonneg_left _ hw).trans (lift hrg hG)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (norm_nonneg (frozenRoughTest c f))
  have hr₁ : w * (Real.sqrt J * ‖frozenRoughTest c r‖) ≤ C*S := by
    apply lift _ hX
    calc
      Real.sqrt J * ‖frozenRoughTest c r‖ ≤ Real.sqrt J * (C*X) :=
        mul_le_mul_of_nonneg_left hrr hs0
      _ = C * (Real.sqrt J * X) := by ring
  exact actual_tested_weighted c ε f r he he1 hw (lift hfg hG) (lift hfr hX)
    hr₀ hr₁ (by ring_nf; exact le_rfl)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
