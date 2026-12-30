import MHDFourCusp.TiltedRawRateEnergy

/-! The raw clock estimate spends the entrance minimum, not its
square root. This gives a uniform small power on the entrance scale. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set
open PressureRows (Chart D db)

theorem raw_drift_budget_le (m : ℝ → ℝ) (a s c E₀ α C : ℝ)
    (hC : 0 ≤ C) (hα : α < 2) (hc : 0 < c) (ha : 0 < m a) (hs : 0 < m s) :
    rawDriftBudget m a s c E₀ α C ≤ C*Real.sqrt E₀ * (m a)/(c*(1-α/2)) := by
  have hp : 0 < 1-α/2 := by linarith only [hα]
  unfold rawDriftBudget
  dsimp only
  have hP : 0 ≤ Time.potential (α/2) (C*Real.sqrt E₀*m a^(α/2)) c (m s) := by
    unfold Time.potential
    exact mul_nonneg (div_nonneg (by positivity) (mul_pos hc hp).le) (Real.rpow_nonneg hs.le _)
  refine (sub_le_self _ hP).trans_eq ?_
  unfold Time.potential
  calc
    _ = (C*Real.sqrt E₀ * ((m a)^(α/2) * (m a)^(1-α/2)))/(c*(1-α/2)) := by ring
    _ = _ := by rw [← Real.rpow_add ha,show α/2+(1-α/2)=1 by ring,Real.rpow_one]

theorem active_clock_length {m : ℝ → ℝ} {a b c : ℝ}
    (h : Time.Clock m a b c) {s : ℝ} (hs : s ∈ Icc a b) :
    s-a ≤ m a / c := by
  let w := h.restrict le_rfl hs.1 hs.2
  let v := fun u => m u + c*(u-a)
  have hv : ContinuousOn v (Icc a s) :=
    w.cont.add (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
  have hdec := Time.nonincrease w.ordered hv (by
    intro u hu
    obtain ⟨d,hd,hdr⟩ := w.falls u hu
    have hk := ((hasDerivAt_id' u).sub_const a).const_mul c
    refine ⟨d+c,?_,by linarith only [hdr]⟩
    simpa only [mul_one] using hd.add hk.hasDerivWithinAt)
  change m s + c*(s-a) ≤ m a + c*(a-a) at hdec
  apply (le_div_iff₀ w.rate).mpr
  rw [mul_comm]
  linarith only [hdec,w.pos s (right_mem_Icc.mpr w.ordered)]

/-- With entrance minimum at most (H\varepsilon^{50}), the raw
numerator drift costs at most a constant times (arepsilon^{48}),
even after restoring the inverse pressure-row amplitude. -/
theorem raw_rate_entry_power {m : ℝ → ℝ} {a b c s ε c₀ H E₀ α C C₀ G G₁ L V : ℝ}
    (w : Time.Clock m a b c) (hs : s ∈ Icc a b)
    (he : 0 < ε) (hc₀ : 0 < c₀) (hc : c₀*ε ≤ c) (hH : 0 ≤ H)
    (hm : m a ≤ H*ε^50) (hα : α < 2)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hG : 0 ≤ G) (hG₁ : 0 ≤ G₁) (hL : 0 ≤ L)
    (hV : V ≤ L*((1+G)*rawDriftBudget m a s c E₀ α C +
      ((s-a)*G₁)*(C₀*Real.sqrt E₀))/ε) :
    V ≤ (L*H*Real.sqrt E₀/c₀ *
      ((1+G)*C/(1-α/2)+G₁*C₀))*ε^48 := by
  have hma := w.pos a (left_mem_Icc.mpr w.ordered)
  have hD : 0 < 1-α/2 := by linarith only [hα]
  have hZ : 0 ≤ ((1+G)*C/(1-α/2)+G₁*C₀) := by positivity
  have hraw := raw_drift_budget_le m a s c E₀ α C hC hα w.rate hma (w.pos s hs)
  have hr := active_clock_length w hs
  have hm₁ : m a/c ≤ (H/c₀)*ε^49 := by
    calc
      _ ≤ (m a)/(c₀*ε) := div_le_div_of_nonneg_left hma.le (mul_pos hc₀ he) hc
      _ ≤ (H*ε^50)/(c₀*ε) := div_le_div_of_nonneg_right hm (mul_pos hc₀ he).le
      _ = _ := by field_simp [hc₀.ne',he.ne']; ring
  have hh : (1+G)*rawDriftBudget m a s c E₀ α C +
      ((s-a)*G₁)*(C₀*Real.sqrt E₀) ≤
      (m a / c)*Real.sqrt E₀*((1+G)*C/(1-α/2)+G₁*C₀) := by
    calc
      _ ≤ (1+G)*(C*Real.sqrt E₀*(m a)/(c*(1-α/2))) +
          ((m a/c)*G₁)*(C₀*Real.sqrt E₀) :=
        add_le_add (mul_le_mul_of_nonneg_left hraw (by positivity))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr hG₁) (by positivity))
      _ = _ := by simp only [div_eq_mul_inv,mul_inv_rev]; ring
  refine hV.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh hL) he.le).trans ?_)
  calc
    _ ≤ L*(((H/c₀)*ε^49)*Real.sqrt E₀*((1+G)*C/(1-α/2)+G₁*C₀))/ε :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm₁ (Real.sqrt_nonneg _)) hZ)
        hL) he.le
    _ = _ := by field_simp [hc₀.ne',he.ne']; ring

/-- The raw drift improves the active lower rate by a power much
smaller than its order-ε leading term. The same label at the
entrance need not minimize there. -/
theorem active_rate_entry_power (q : Chart) (p p₀ : Point) (h₀ : q.Valid p₀)
    {ε A D₀ R S H G k branch lapse v : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1)
    (hA : 0 ≤ A) (hD₀ : 0 ≤ D₀) (hR : 0 ≤ R) (hS : 0 ≤ S) (hH : 0 ≤ H) (hG : 0 ≤ G)
    (hJ₀ : q.J p₀ ≤ A*ε^48)
    (hreg₀ : |D db (fun y => (q.frame y).σ) p₀ - (q.frame p₀).ΛU (q.frame p₀).V| ≤ R)
    (hsig₀ : |(q.frame p₀).σ| ≤ S) (hgrad₀ : |D db q.J p₀| ≤ H*Real.sqrt (q.J p₀))
    (hdrift : |rawRateNumerator q p-rawRateNumerator q p₀| ≤ D₀*ε^48)
    (hbranch : k ≤ branch) (hlapse : |lapse| ≤ G)
    (hv : v = branch+lapse*rawRateNumerator q p) :
    k-G*(D₀+R*A+H*S*Real.sqrt A)*ε^24 ≤ v := by
  have hpow : ε^48 ≤ ε^24 := by
    rw [show (48:ℕ) = 24+24 by decide,pow_add]
    exact mul_le_of_le_one_right (pow_nonneg he.le _) (pow_le_one₀ he.le he₁)
  have hsqrt : Real.sqrt (A*ε^48) = Real.sqrt A*ε^24 := by
    rw [Real.sqrt_mul hA,show ε^48=(ε^24)^2 by ring, Real.sqrt_sq (pow_nonneg he.le _)]
  apply active_rate_of_raw_drift q p p₀ h₀ (room := A*ε^48) (Δj := 0)
    hR hG hH hS (by simpa only [add_zero] using hJ₀)
    hreg₀ hsig₀ hgrad₀ hdrift hbranch hlapse hv
  rw [add_zero,hsqrt]
  have hp : D₀*ε^48+R*(A*ε^48)+H*S*(Real.sqrt A*ε^24) ≤
      (D₀+R*A+H*S*Real.sqrt A)*ε^24 := by
    calc
      _ ≤ D₀*ε^24+R*(A*ε^24)+H*S*(Real.sqrt A*ε^24) := add_le_add_right
        (add_le_add (mul_le_mul_of_nonneg_left hpow hD₀)
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hA) hR)) _
      _ = _ := by ring
  linarith only [mul_le_mul_of_nonneg_left hp hG,show
    G*((D₀+R*A+H*S*Real.sqrt A)*ε^24) = G*(D₀+R*A+H*S*Real.sqrt A)*ε^24 by ring]

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_entry_power

#print axioms MHDFourCusp.MHD.PressureWord.Top.active_rate_entry_power
