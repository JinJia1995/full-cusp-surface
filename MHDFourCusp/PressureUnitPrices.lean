import MHDFourCusp.PrefixUnitUpper

/-! Arithmetic of the separated costs. The actual recovery term
has degree at most four in inverse amplitude before the one conversion
of raw to measured mass. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp
open Recovery.Product

theorem topCost_change_units (N : ℕ) (U T B M H a : ℝ) (ha : 1 ≤ a) :
    topCost N U (a*T) B M H (a*T) 1 ≤ a^4 * topCost N U T B M H T 1 := by
  have hr : rowCost N U (a*T) = a * rowCost N U T := by
    unfold rowCost nonlinearCost
    ring
  have hd : reducedCost N U (a*T) = a * reducedCost N U T := by
    unfold reducedCost nonlinearCost singleCost
    ring
  have hh : Recovery.hitFactor N B (a*T) 1 = a^2 * Recovery.hitFactor N B T 1 := by
    unfold Recovery.hitFactor
    ring
  have hp : a^2 ≤ a^4 := pow_le_pow_right₀ ha (by decide)
  have h₁ := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (Recovery.fineFactor_nonneg M H) (sq_nonneg (reducedCost N U T)))
  have h₂ := mul_le_mul_of_nonneg_right hp
    (mul_nonneg (TopTest.Jet.roughCost_nonneg (Fin 2) M H)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (rowCost N U T))))
  unfold topCost
  rw [hr,hd,hh]
  nlinarith only [h₁,h₂]

theorem errorCost_change_units (N : ℕ) (U T a : ℝ) :
    errorCost N U (a*T) = a^2 * errorCost N U T := by
  unfold errorCost rowCost nonlinearCost
  ring

theorem volumePrice_change_units (N : ℕ) (U T B M H Q₀ a : ℝ)
    (ha : 1 ≤ a) (hQ : 0 ≤ Q₀) :
    volumePrice_units N U (a*T) B M H (a^2*M) (a^2*Q₀) ≤
      a^6 * volumePrice_units N U T B M H M Q₀ := by
  have hgeo : StripNorm.geoSourceCost (Fin 2) (a^2*M) H =
      a^2 * StripNorm.geoSourceCost (Fin 2) M H := by
    unfold StripNorm.geoSourceCost
    rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
    ring
  unfold volumePrice_units
  rw [hgeo,errorCost_change_units]
  have h := topCost_change_units N U T B M H a ha
  refine (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)))
    (mul_nonneg (sq_nonneg a) hQ)).trans_eq ?_
  ring

theorem surcharge_change_units (N : ℕ) (B M H T a : ℝ) :
    Recovery.surcharge N B M H (a*T) 1 =
      a^2 * Recovery.surcharge N B M H T 1 := by
  unfold Recovery.surcharge Recovery.coefficient Recovery.hitFactor
  ring

theorem familyValue_change_units (N : ℕ) (A S a : ℝ) :
    familyValue N (a*A) S = a^2 * familyValue N A S := by
  unfold familyValue Products.cost
  ring

theorem exchangePrice_change_units (N : ℕ) (c₀ H₀ R A S Q₀ a : ℝ)
    (ha : 1 ≤ a) (hc : 0 ≤ c₀) (hH : 0 ≤ H₀) (hQ : 0 ≤ Q₀) :
    exchangePriceAt N c₀ H₀ R (a*A) S (a^2*Q₀) ≤
      a^4 * exchangePriceAt N c₀ H₀ R A S Q₀ := by
  have hcost : Products.cost N (a*A) S = a * Products.cost N A S := by
    unfold Products.cost
    ring
  have hh : 1 + a^2*Q₀ ≤ a^2*(1+Q₀) := by
    have hp : 1 ≤ a^2 := one_le_pow₀ ha
    linarith only [hp]
  have hp := mul_le_mul_of_nonneg_left hh (sq_nonneg (a * Products.cost N A S))
  have hmult : 0 ≤ Top.multiplier N c₀ * Top.gainCost H₀ R :=
    mul_nonneg (by unfold Top.multiplier; positivity) (Top.gainCost_nonneg hH R)
  unfold exchangePriceAt
  rw [hcost]
  have hp' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 2))
    (mul_nonneg (Nat.cast_nonneg (StripNorm.topWords Index N).card) hmult)
  linarith only [hp']

theorem geoCost_change_units (P F G a : ℝ)
    (ha : 1 ≤ a) (hP : 0 ≤ P) (hF : 0 ≤ F) :
    geoCost (a*P) (a^4*F) G ≤ a^5 * geoCost P F G := by
  have h₁ : 1+4*(a*P) ≤ a*(1+4*P) := by linarith only [ha]
  have h₂ := mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (mul_nonneg (pow_nonneg (zero_le_one.trans ha) 4) hF))
  unfold geoCost GeometryCost.multiplier
  norm_num only [Fintype.card_fin, Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ Real.sqrt (2*G)+3/2)).trans_eq ?_
  ring

theorem coefficientCost_change_units (H P a : ℝ)
    (ha : 1 ≤ a) (hH : 0 ≤ H) (hP : 0 ≤ P) :
    coefficientCost H (a*P) ≤ a^4 * coefficientCost H P := by
  have h₂ : a ≤ a^2 := by
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right ha (zero_le_one.trans ha)
  have h : LocalOperator.changeCost (Fin 2) (a*P) ≤
      a^2 * LocalOperator.changeCost (Fin 2) P := by
    unfold LocalOperator.changeCost
    norm_num only [Fintype.card_fin, Nat.cast_ofNat]
    nlinarith only [mul_le_mul_of_nonneg_right h₂ hP]
  have hs := pow_le_pow_left₀ (by unfold LocalOperator.changeCost; positivity :
    0 ≤ LocalOperator.changeCost (Fin 2) (a*P)) h 2
  unfold coefficientCost
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hH) zero_le_two).trans_eq (by ring)

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.volumePrice_change_units
#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.coefficientCost_change_units
