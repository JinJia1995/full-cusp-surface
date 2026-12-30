import MHDFourCusp.PressureClockIntegral

/-!
# Accumulated dissipation with the actual initial minimum

We integrate the energy and the favorable term together. Each of the three coefficients keeps its own exponent of the minimum spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set

variable {a b t c₀ G₉ G₄ G₁ Λ : ℝ} {m F W : ℝ → ℝ}

def combinedPotential (G₉ G₄ G₁ c₀ x : ℝ) :=
  Time.potential (9/10) G₉ c₀ x + Time.potential (4/5) G₄ c₀ x +
    Time.potential (1/2) G₁ c₀ x

def combinedRate (G₉ G₄ G₁ x : ℝ) :=
  G₉ * x ^ (-(9:ℝ)/10) + G₄ * x ^ (-(4:ℝ)/5) + G₁ * x ^ (-(1:ℝ)/2)

theorem accumulate_combined (h : Time.Clock m a b c₀)
    (h₉ : 0 ≤ G₉) (h₄ : 0 ≤ G₄) (h₁ : 0 ≤ G₁) (hΛ : 0 ≤ Λ)
    (cf : ContinuousOn F (Icc a b)) (cw : ContinuousOn W (Icc a b))
    (hn : ∀ s ∈ Icc a b, 0 ≤ F s ∧ 0 ≤ W s)
    (hd : ∀ s ∈ Ico a b, ∃ v, HasDerivWithinAt F v (Ici s) s ∧
      v + W s ≤ combinedRate G₉ G₄ G₁ (m s) * F s + Λ)
    (ht : t ∈ Icc a b) :
    F t + (∫ s in a..t, W s) ≤
      Real.exp (combinedPotential G₉ G₄ G₁ c₀ (m a)) * (F a + Λ * (t-a)) := by
  let P := fun s => combinedPotential G₉ G₄ G₁ c₀ (m s)
  have e₉ : (9:ℝ)/10 < 1 := by norm_num
  have e₄ : (4:ℝ)/5 < 1 := by norm_num
  have e₁ : (1:ℝ)/2 < 1 := by norm_num
  have cp : ContinuousOn P (Icc a b) :=
    ((h.continuousPotential e₉ G₉).add (h.continuousPotential e₄ G₄)).add
      (h.continuousPotential e₁ G₁)
  have amp (s : ℝ) (hs : s ∈ Icc a b) :
      1 ≤ Real.exp (P s) ∧ Real.exp (P s) ≤ Real.exp (P a) := by
    have mono {θ G : ℝ} (hθ : θ < 1) (hG : 0 ≤ G) :
        0 ≤ Time.potential θ G c₀ (m s) ∧
        Time.potential θ G c₀ (m s) ≤ Time.potential θ G c₀ (m a) := by
      have hk := div_nonneg hG (mul_nonneg h.rate.le (sub_nonneg.mpr hθ.le))
      unfold Time.potential
      exact ⟨mul_nonneg hk (Real.rpow_nonneg (h.pos s hs).le _),
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (h.pos s hs).le (fall h hs) (sub_nonneg.mpr hθ.le)) hk⟩
    obtain ⟨p₉,m₉⟩ := mono e₉ h₉
    obtain ⟨p₄,m₄⟩ := mono e₄ h₄
    obtain ⟨p₁,m₁⟩ := mono e₁ h₁
    exact ⟨Real.one_le_exp (add_nonneg (add_nonneg p₉ p₄) p₁),
      Real.exp_le_exp.mpr (add_le_add (add_le_add m₉ m₄) m₁)⟩
  let B := Real.exp (P a) * Λ
  have inc := Icc_subset_Icc_right (a := a) ht.2
  have hE : Real.exp (P t) * F t ≤ Real.exp (P a) * F a +
      ∫ s in a..t, B - W s := by
    apply Top.integrate_right ht.1 ((cp.rexp.mul cf).mono inc)
      (continuousOn_const.sub (cw.mono inc))
    intro s hu
    have hi : s ∈ Ico a b := ⟨hu.1,hu.2.trans_le ht.2⟩
    have hz := Ico_subset_Icc_self hi
    obtain ⟨v,hv,hv'⟩ := hd s hi
    obtain ⟨v₉,hv₉,hd₉⟩ := h.potentialRate e₉ h₉ s hi
    obtain ⟨v₄,hv₄,hd₄⟩ := h.potentialRate e₄ h₄ s hi
    obtain ⟨v₁,hv₁,hd₁⟩ := h.potentialRate e₁ h₁ s hi
    have hp : HasDerivWithinAt P (v₉ + v₄ + v₁) (Ici s) s :=
      (hv₉.add hv₄).add hv₁
    have hh : v₉ + v₄ + v₁ ≤ -combinedRate G₉ G₄ G₁ (m s) := by
      rw [← neg_div] at hd₉ hd₄ hd₁
      unfold combinedRate
      linarith only [hd₉, hd₄, hd₁]
    obtain ⟨a₀,a₁⟩ := amp s hz
    refine ⟨_,hp.exp.mul hv,?_⟩
    have hp₀ := zero_le_one.trans a₀
    have hh₁ := mul_le_mul_of_nonneg_left hv' hp₀
    have hh₂ := mul_le_mul_of_nonneg_right hh (mul_nonneg hp₀ (hn s hz).1)
    have hh₃ := le_mul_of_one_le_left (hn s hz).2 a₀
    have hh₄ := mul_le_mul_of_nonneg_right a₁ hΛ
    change Real.exp (P s) * (v₉ + v₄ + v₁) * F s + Real.exp (P s) * v ≤ B - W s
    unfold B
    linarith only [hh₁, hh₂, hh₃, hh₄]
  have hw : ContinuousOn W (uIcc a t) := by rw [uIcc_of_le ht.1]; exact cw.mono inc
  rw [intervalIntegral.integral_sub intervalIntegrable_const hw.intervalIntegrable,
    intervalIntegral.integral_const,smul_eq_mul] at hE
  have hh : F t ≤ Real.exp (P t) * F t := le_mul_of_one_le_left (hn t ht).1 (amp t ht).1
  change _ ≤ Real.exp (P a) * _
  unfold B at hE
  linarith only [hE,hh]

end MHDFourCusp.MHD.PressureWord.Closing
end

#print axioms MHDFourCusp.MHD.PressureWord.Closing.accumulate_combined
