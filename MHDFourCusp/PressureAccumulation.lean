import MHDFourCusp.PressureCriterion
import MHDFourCusp.PressureClockIntegral

/-!
# Accumulated dissipation with the actual initial minimum

We integrate the energy and the favorable term together. The exponent
in the resulting estimate is proportional to the one tenth power of
the initial spacing. The argument only requires right derivatives.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Closing
open Cusp Set
open PressureRows (Chart Eigen)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph Bounds)
open Top (Tube μ)
open Hierarchy (sliceSup energy damping augmented vol EndSigns bigBound CollarData)
open LowerMatrix (Prepared)
open scoped ContDiff

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν δ c L : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
  {V S δ₁ B C j J₀ T A I E Z O : ℝ}


variable {a b₁ Γ Λ : ℝ} {m F W : ℝ → ℝ}

def amplification (Γ c₀ m : ℝ) := Real.exp (Time.potential (9/10) Γ c₀ m)

theorem amplification_eq (Γ c₀ m : ℝ) :
    amplification Γ c₀ m = Real.exp (10 * Γ/c₀ * m ^ ((1:ℝ)/10)) := by
  rw [amplification,Time.potential,show (1:ℝ)-9/10 = 1/10 by norm_num]
  congr 1
  ring

theorem amp (h : Time.Clock m a b₁ c₀) (hΓ : 0 ≤ Γ) (ht : t ∈ Icc a b₁) :
    1 ≤ amplification Γ c₀ (m t) ∧
      amplification Γ c₀ (m t) ≤ amplification Γ c₀ (m a) := by
  have hp := (h.pos t ht).le
  have hc := h.rate
  rw [amplification_eq,amplification_eq]
  exact ⟨Real.one_le_exp (by positivity),Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp (fall h ht) (by norm_num)) (by positivity))⟩

private theorem weight_step {E W A a p v : ℝ}
    (he : 0 ≤ E) (hw : 0 ≤ W) (ha : 1 ≤ a)
    (hp : p ≤ -A) (hd : v + W ≤ A * E + Λ) :
    a * p * E + a * v ≤ a * Λ - W := by
  have hh := zero_le_one.trans ha
  linarith only [mul_le_mul_of_nonneg_left hd hh,
    mul_le_mul_of_nonneg_right hp (mul_nonneg hh he),le_mul_of_one_le_left hw ha]

theorem accumulate (h : Time.Clock m a b₁ c₀) (hΓ : 0 ≤ Γ) (hΛ : 0 ≤ Λ)
    (cf : ContinuousOn F (Icc a b₁)) (cw : ContinuousOn W (Icc a b₁))
    (hn : ∀ s ∈ Icc a b₁, 0 ≤ F s ∧ 0 ≤ W s)
    (hd : ∀ s ∈ Ico a b₁, ∃ v, HasDerivWithinAt F v (Ici s) s ∧
      v + W s ≤ Γ * m s ^ (-(9:ℝ)/10) * F s + Λ)
    (ht : t ∈ Icc a b₁) :
    F t + (∫ s in a..t, W s) ≤ amplification Γ c₀ (m a) * (F a + Λ * (t-a)) := by
  let P := fun s => Time.potential ((9:ℝ)/10) Γ c₀ (m s)
  have hs : (9:ℝ)/10 < 1 := by norm_num
  have cp : ContinuousOn P (Icc a b₁) := h.continuousPotential hs Γ
  let B := Real.exp (P a) * Λ
  have inc := Icc_subset_Icc_right (a := a) ht.2
  have he : Real.exp (P t) * F t ≤ Real.exp (P a) * F a +
      ∫ s in a..t, B - W s := by
    apply Top.integrate_right ht.1 ((cp.rexp.mul cf).mono inc)
      (continuousOn_const.sub (cw.mono inc))
    intro s hu
    have hi : s ∈ Ico a b₁ := ⟨hu.1,hu.2.trans_le ht.2⟩
    have hz := Ico_subset_Icc_self hi
    obtain ⟨v,hv,hv'⟩ := hd s hi
    obtain ⟨p,hp,hp'⟩ := h.potentialRate hs hΓ s hi
    rw [← neg_div] at hp'
    obtain ⟨h₁,h₂⟩ := amp h hΓ hz
    refine ⟨_,hp.exp.mul hv,?_⟩
    exact (weight_step (hn _ hz).1 (hn _ hz).2 h₁ hp' hv').trans
      (sub_le_sub (mul_le_mul_of_nonneg_right h₂ hΛ) le_rfl)
  have hw : ContinuousOn W (uIcc a t) := by rw [uIcc_of_le ht.1]; exact cw.mono inc
  rw [intervalIntegral.integral_sub intervalIntegrable_const hw.intervalIntegrable,
    intervalIntegral.integral_const,smul_eq_mul] at he
  have hh : F t ≤ Real.exp (P t) * F t := le_mul_of_one_le_left (hn _ ht).1 (amp h hΓ ht).1
  change _ ≤ Real.exp (P a) * _
  unfold B at he
  linarith only [he,hh]

end MHDFourCusp.MHD.PressureWord.Closing
end
