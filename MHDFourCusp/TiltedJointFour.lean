import MHDFourCusp.TiltedJointAmplification

/-!
# Common order, small amplitude and integrated cost on the four clocks

The order is chosen using only the coefficient of ε/m.  The three
integrable coefficients can then depend on the order and the amplitude.
The face rate need not be bounded as ε tends to zero: a loss of four
powers is permitted here, for instance on an ε⁴-spacing collar.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set
open Closing (combinedRate combinedPotential accumulate_combined)

/-- This is the inequality in `Top.Large`, simultaneously for all four
charts, even when the clock speed and height differ between charts. -/
theorem four_critical_orders (C κ : Family → ℝ) :
    ∃ n : ℕ, 32 ≤ n ∧ ∀ N ≥ n, ∀ i : Family, ∀ ε : ℝ, 0 < ε →
      ∀ p : ℝ, p ≤ N → 1 < Weights.b (Weights.s₀ 3) N p -
        (1+1/20) * p - C i * ε / (2 * (κ i * ε)) := by
  choose n hn using fun i => Weights.choose_order 3 (C i / (2*κ i))
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image n ⟨Family.leftFast,Finset.mem_univ _⟩
  refine ⟨max 32 (n j),le_max_left _ _,?_⟩
  intro N hN i ε he p hp
  rw [← mul_assoc 2, mul_div_mul_right _ _ he.ne']
  exact (hn i N ((hj i (Finset.mem_univ _)).trans ((le_max_right _ _).trans hN))).2 p hp

theorem small_exponent_continuous (κ R : ℝ) {g₉ g₄ g₁ : ℝ → ℝ}
    (h₉ : Continuous g₉) (h₄ : Continuous g₄) (h₁ : Continuous g₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 ≤ ε → ε ≤ δ →
      exponentBound κ R ε (g₉ ε) (g₄ ε) (g₁ ε) ≤ Real.log 2 := by
  let f := fun e => exponentBound κ R e (g₉ e) (g₄ e) (g₁ e)
  have h : Continuous f := by unfold f exponentBound; fun_prop
  have hz : f 0 < Real.log 2 := by
    simpa [f,exponentBound] using Real.log_pos (by norm_num : (1:ℝ) < 2)
  obtain ⟨δ,hδ,hb⟩ := Metric.isOpen_iff.mp (isOpen_lt h continuous_const) 0 hz
  refine ⟨δ/2,by positivity,fun ε hε hε' => le_of_lt (hb ?_)⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hε]
  linarith

/-- A single radius for a finite set of chart-wise estimates. The inner
predicate can still quantify over all cuts and all positive prefixes. -/
theorem four_radii {P : Family → ℝ → Prop}
    (h : ∀ i, ∃ δ : ℝ, 0 < δ ∧ ∀ ε, 0 < ε → ε ≤ δ → P i ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ i, P i ε := by
  choose δ hδ hp using h
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image δ ⟨Family.leftFast,Finset.mem_univ _⟩
  exact ⟨min 1 (δ j),lt_min zero_lt_one (hδ j),min_le_left _ _,fun ε he hε i =>
    hp i ε he (hε.trans ((min_le_right _ _).trans (hj i (Finset.mem_univ _))))⟩

variable {a b t κ R ε Λ L : ℝ} {m : ℝ → ℝ}

/-- Strict positivity at the last slice is sufficient; no lower bound
on the terminal spacing survives in the time integral. -/
theorem clock_duration (hc : Time.Clock m a b (κ*ε)) (hk : 0 < κ) (he : 0 < ε)
    (hstart : m a ≤ R * ε^50) (ht : t ∈ Icc a b) :
    t-a ≤ R/κ * ε^49 := by
  have hh : m t ≤ m a + ∫ _ in a..t, -(κ*ε) := by
    refine Top.integrate_right ht.1 (hc.cont.mono (Icc_subset_Icc_right ht.2))
      continuousOn_const ?_
    exact fun u hu => hc.falls u ⟨hu.1,hu.2.trans_le ht.2⟩
  rw [intervalIntegral.integral_const,smul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ (mul_pos hk he)
  calc
    (t-a)*(κ*ε) ≤ R * ε^50 := by linarith only [hh,hstart,hc.pos t ht]
    _ = R/κ * ε^49 * (κ*ε) := by field_simp; ring

theorem face_gain (hc : Time.Clock m a b (κ*ε)) (hk : 0 < κ) (he : 0 < ε)
    (hstart : m a ≤ R * ε^50) (ht : t ∈ Icc a b)
    (hΛ : 0 ≤ Λ) (hL : Λ * ε^4 ≤ L) (hR : 0 ≤ R) :
    Λ*(t-a) ≤ L*(R/κ)*ε^45 := by
  calc
    _ ≤ Λ * (R/κ * ε^49) :=
      mul_le_mul_of_nonneg_left (clock_duration hc hk he hstart ht) hΛ
    _ = (Λ*ε^4)*(R/κ)*ε^45 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hL (div_nonneg hR hk.le)) (pow_nonneg he.le _)

/-- The order and all five functions of the chart are fixed before δ.
Only the differential inequality is used, not a bound on its integral. -/
theorem four_prefixes (κ R L : Family → ℝ) (g₉ g₄ g₁ : Family → ℝ → ℝ)
    (hk : ∀ i, 0 < κ i) (hR : ∀ i, 0 ≤ R i)
    (h₉ : ∀ i, Continuous (g₉ i)) (h₄ : ∀ i, Continuous (g₄ i))
    (h₁ : ∀ i, Continuous (g₁ i)) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ i : Family,
    ∀ {a b t Λ : ℝ} {m F W : ℝ → ℝ},
      Time.Clock m a b (κ i*ε) → m a ≤ R i*ε^50 →
      0 ≤ g₉ i ε → 0 ≤ g₄ i ε → 0 ≤ g₁ i ε → 0 ≤ Λ → Λ*ε^4 ≤ L i →
      ContinuousOn F (Icc a b) → ContinuousOn W (Icc a b) →
      (∀ s ∈ Icc a b, 0 ≤ F s ∧ 0 ≤ W s) →
      (∀ s ∈ Ico a b, ∃ v, HasDerivWithinAt F v (Ici s) s ∧
        v + W s ≤ combinedRate (g₉ i ε) (g₄ i ε) (g₁ i ε) (m s) * F s + Λ) →
      t ∈ Icc a b → F t + (∫ s in a..t, W s) ≤
        2 * (F a + L i * (R i/κ i) * ε^45) := by
  apply four_radii
  intro i
  obtain ⟨δ,hδ,hsmall⟩ := small_exponent_continuous (κ i) (R i) (h₉ i) (h₄ i) (h₁ i)
  refine ⟨δ,hδ,?_⟩
  intro ε he hε a b t Λ m F W hc hx h9 h4 h1 hΛ hL cf cw hn hd ht
  have ha := left_mem_Icc.mpr hc.ordered
  have hp := (exponent_bound he (hk i) (hR i) h9 h4 h1 (hc.pos a ha).le hx).trans
    (hsmall ε he.le hε)
  have h := Real.exp_le_exp.mpr hp
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
  exact (accumulate_combined hc h9 h4 h1 hΛ cf cw hn hd ht).trans
    (mul_le_mul h (add_le_add le_rfl (face_gain hc (hk i) he hx ht hΛ hL (hR i)))
      (add_nonneg (hn a ha).1 (mul_nonneg hΛ (sub_nonneg.mpr ht.1))) (by norm_num))

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
