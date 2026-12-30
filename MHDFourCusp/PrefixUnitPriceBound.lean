import MHDFourCusp.PressureUnitPrices
import MHDFourCusp.PressureThreeGain

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.UnitUpperCosts
open Cusp MHD MHD.PressureWord
open Hierarchy

variable {i : Family} {κ R D S G L : ℝ} {N : ℕ}
variable (w : UnitUpperCosts i κ R D N S G L)

theorem price₄_bound {M H H₀ c ε C : ℝ}
    (hM : 1 ≤ M) (hH : 1 ≤ H) (hH₀ : 0 ≤ H₀)
    (hc : 0 ≤ c) (he : 0 < ε) (hu : ε ≤ 1) (hC : 0 ≤ C) :
    w.price₄ M H H₀ (c*ε) ε (C/ε^2) ≤ w.price₄ M H H₀ c 1 C / ε^6 := by
  let a := ε⁻¹
  have ha : 1 ≤ a := (one_le_inv₀ he).mpr hu
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have hQ : 0 ≤ a^2 * C := mul_nonneg (sq_nonneg _) hC
  have hS : 0 ≤ Recovery.surcharge N w.B M H w.T 1 := by
    unfold Recovery.surcharge Recovery.coefficient Recovery.hitFactor Recovery.cost Recovery.stateCost Recovery.geoCost
    have hcol := StripNorm.columnCost_one hM
    have hgeo := StripNorm.geoCost_one hM
    have hf := Recovery.fineFactor_nonneg M H
    positivity
  have hE : 0 ≤ exchangePriceAt N c H₀ R w.A S C := by
    unfold exchangePriceAt Top.multiplier
    have hg := Top.gainCost_nonneg hH₀ R
    positivity
  have hE' : exchangePriceAt N (c*ε) H₀ R (a*w.A) S (a^2*C) ≤
      exchangePriceAt N c H₀ R (a*w.A) S (a^2*C) := by
    unfold exchangePriceAt Top.multiplier
    have h := mul_le_of_le_one_right hc hu
    have hp := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 1+1/20)
    have hg := Top.gainCost_nonneg hH₀ R
    gcongr
  have h1 : (1:ℝ) ≤ a^6 := one_le_pow₀ ha
  have h2 : a^2 ≤ a^6 := pow_le_pow_right₀ ha (by decide)
  have h4 : a^4 ≤ a^6 := pow_le_pow_right₀ ha (by decide)
  have hS' := (le_of_eq (surcharge_change_units N w.B M H w.T a)).trans
    (mul_le_mul_of_nonneg_right h2 hS)
  have hE'' := (hE'.trans (exchangePrice_change_units N c H₀ R w.A S C a ha hc hH₀ hC)).trans
    (mul_le_mul_of_nonneg_right h4 hE)
  have hV := volumePrice_change_units N (bigBound S R G L) w.T w.B M H C a ha hC
  have h := add_le_add (add_le_add (add_le_add h1 hS') hE'') hV
  unfold price₄
  simp only [div_one, one_pow] 
  rw [show w.T/ε = a*w.T by simp [a,div_eq_inv_mul],
    show w.A/ε = a*w.A by simp [a,div_eq_inv_mul],
    show C/ε^2 = a^2*C by simp [a,div_eq_inv_mul,inv_pow],
    show M/ε^2 = a^2*M by simp [a,div_eq_inv_mul,inv_pow]]
  exact h.trans_eq (by simp [a,div_eq_inv_mul,inv_pow]; ring)

theorem price₁_bound {H ε C : ℝ} (hH : 0 ≤ H)
    (he : 0 < ε) (hu : ε ≤ 1) (hC : 0 ≤ C) :
    w.price₁ H ε (C/ε^2) ≤ w.price₁ H 1 C / ε^7 := by
  let a := ε⁻¹
  have ha : 1 ≤ a := (one_le_inv₀ he).mpr hu
  have ha0 : 0 ≤ a := zero_le_one.trans ha
  have h1 : (1:ℝ) ≤ a^2 := one_le_pow₀ ha
  have h4 : a^4 ≤ a^7 := pow_le_pow_right₀ ha (by decide)
  have h6 : a^6 ≤ a^7 := pow_le_pow_right₀ ha (by decide)
  have hv : 0 ≤ familyValue N w.A S := by unfold familyValue; positivity
  have hgeo := GeometryCost.multiplier_nonneg (Fin 2) w.hp w.hf (Real.sqrt_nonneg (2*G))
  have hc : 0 ≤ coefficientCost H w.P := by unfold coefficientCost; positivity
  have hy : 1+a^2*C ≤ a^2*(1+C) := by linarith only [h1]
  have hv' : familyValue N (a*w.A) S * (1+a^2*C) ≤
      a^7 * (familyValue N w.A S * (1+C)) := by
    rw [familyValue_change_units]
    refine (mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg _) hv)).trans ?_
    calc
      _ = a^4 * (familyValue N w.A S * (1+C)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h4 (mul_nonneg hv (by positivity))
  have hg := (mul_le_mul_of_nonneg_right (geoCost_change_units w.P w.F G a ha w.hp w.hf)
    (mul_nonneg (sq_nonneg _) hC)).trans_eq (by ring : _ = a^7*(geoCost w.P w.F G*C))
  have hc' : 2 * coefficientCost H (a*w.P) * (a^2*C) ≤
      a^7 * (2 * coefficientCost H w.P * C) := by
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (coefficientCost_change_units H w.P a ha hH w.hp) zero_le_two)
      (mul_nonneg (sq_nonneg _) hC)).trans ?_
    calc
      _ = a^6 * (2*coefficientCost H w.P*C) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (mul_nonneg (mul_nonneg zero_le_two hc) hC)
  unfold price₁
  simp only [div_one, one_pow]
  rw [show w.A/ε = a*w.A by simp [a,div_eq_inv_mul],
    show C/ε^2 = a^2*C by simp [a,div_eq_inv_mul,inv_pow],
    show w.P/ε = a*w.P by simp [a,div_eq_inv_mul],
    show w.F/ε^4 = a^4*w.F by simp [a,div_eq_inv_mul,inv_pow]]
  exact (add_le_add (add_le_add hv' hg) hc').trans_eq (by simp [a,div_eq_inv_mul,inv_pow]; ring)

end MHDFourCusp.Terminal.EntranceCell.UnitUpperCosts
end
