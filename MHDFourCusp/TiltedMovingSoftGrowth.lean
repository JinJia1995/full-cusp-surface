import MHDFourCusp.TiltedMovingSoftClock

/-!
# Integral of the modified rate with the actual initial minimum

The extra ratio of the two bases has no effect on the initial
power 1/10. The exponent used at a single point can be arbitrarily
close to one. Constants depend on the order through a > 0.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 6200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Set Topology Filter

variable {a r m c G ε κ R s t : ℝ} {μ E : ℝ → ℝ}

def potential (a r c G m : ℝ) :=
  Time.potential (1-a/20) (G*r^((1:ℝ)/10-a/20)) c m

theorem potential_start (a c G : ℝ) (hr : 0 < r) :
    potential a r c G r = G/(c*(a/20))*r^((1:ℝ)/10) := by
  unfold potential Time.potential
  rw [show 1-(1-a/20) = a/20 by ring,div_mul_eq_mul_div,mul_assoc G,
    ← Real.rpow_add hr,sub_add_cancel]
  ring

theorem potential_diff (h : Time.Clock μ s t c) (ha : 0 < a) (hG : 0 ≤ G)
    {y : ℝ} (hy : y ∈ Ico s t) :
    ∃ v, HasDerivWithinAt (fun z => potential a (μ s) c G (μ z)) v (Ici y) y ∧
      v ≤ -(G * rate a (μ s) (μ y)) := by
  have hr := h.pos s (left_mem_Icc.mpr h.ordered)
  have hm := h.pos y (Ico_subset_Icc_self hy)
  rw [rate_eq a hr hm,← mul_assoc]
  exact h.potentialRate (show 1-a/20 < 1 by linarith only [ha])
    (mul_nonneg hG (Real.rpow_nonneg hr.le _)) y hy

theorem additive (h : Time.Clock μ s t c) (ha : 0 < a) (hG : 0 ≤ G)
    (he : ContinuousOn E (Icc s t))
    (hd : ∀ y ∈ Ico s t, ∃ v, HasDerivWithinAt E v (Ici y) y ∧
      v ≤ G * rate a (μ s) (μ y)) :
    E t - E s ≤ G/(c*(a/20))*(μ s)^((1:ℝ)/10) := by
  have hr := h.pos s (left_mem_Icc.mpr h.ordered)
  have hβ : 1-a/20 < 1 := by linarith only [ha]
  have hK := mul_nonneg hG (Real.rpow_nonneg hr.le ((1:ℝ)/10-a/20))
  have pay := Time.additive h hβ hK he (by
    intro y hy
    obtain ⟨v,dv,le⟩ := hd y hy
    refine ⟨v,dv,?_⟩
    rwa [rate_eq a hr (h.pos y (Ico_subset_Icc_self hy)),← mul_assoc] at le)
  exact (pay.trans (sub_le_self _ (h.bounds hβ hK).1)).trans_eq (potential_start a c G hr)

theorem growth (h : Time.Clock μ s t c) (ha : 0 < a) (hG : 0 ≤ G)
    (he : ContinuousOn E (Icc s t)) (hp : ∀ y ∈ Icc s t, 0 ≤ E y)
    (hd : ∀ y ∈ Ico s t, ∃ v, HasDerivWithinAt E v (Ici y) y ∧
      v ≤ G * rate a (μ s) (μ y) * E y) :
    E t ≤ Real.exp (G/(c*(a/20))*(μ s)^((1:ℝ)/10)) * E s := by
  let P := fun y => potential a (μ s) c G (μ y)
  have hr := h.pos s (left_mem_Icc.mpr h.ordered)
  have hβ : 1-a/20 < 1 := by linarith only [ha]
  have hK := mul_nonneg hG (Real.rpow_nonneg hr.le ((1:ℝ)/10-a/20))
  have cp : ContinuousOn P (Icc s t) := h.continuousPotential hβ _
  have dec : Real.exp (P t) * E t ≤ Real.exp (P s) * E s := by
    refine Time.nonincrease h.ordered (cp.rexp.mul he) ?_
    intro y hy
    obtain ⟨v,dv,le⟩ := hd y hy
    obtain ⟨d,dp,bound⟩ := potential_diff h ha hG hy
    have dx : HasDerivWithinAt P d (Ici y) y := dp
    refine ⟨_,dx.exp.mul dv,?_⟩
    have inc := mul_le_mul_of_nonneg_right bound (hp y (Ico_subset_Icc_self hy))
    have good : d*E y+v ≤ 0 := by linarith only [inc,le]
    rw [mul_assoc,← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le good
  have top : 1 ≤ Real.exp (P t) := Real.one_le_exp (h.bounds hβ hK).1
  have first : P s = G/(c*(a/20))*(μ s)^((1:ℝ)/10) := potential_start a c G hr
  rw [← first]
  exact (le_mul_of_one_le_left (hp t (right_mem_Icc.mpr h.ordered)) top).trans dec

theorem gain (ha : 0 < a) (hk : 0 < κ) (hG : 0 ≤ G) (hR : 0 ≤ R)
    (he : 0 < ε) (hr : 0 ≤ r) (cap : r ≤ R*ε^51) :
    (G/ε^4)/(κ*ε*(a/20))*r^((1:ℝ)/10) ≤
      (G/(κ*(a/20))*R^((1:ℝ)/10))*ε^((1:ℝ)/10) := by
  have c : (ε^51)^((1:ℝ)/10) = ε^5*ε^((1:ℝ)/10) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul he.le,
      show (↑(51:ℕ):ℝ)*(1/10) = ↑(5:ℕ)+(1/10) by norm_num,Real.rpow_add he,Real.rpow_natCast]
  have step := Real.rpow_le_rpow hr cap (by norm_num : (0:ℝ) ≤ 1/10)
  rw [Real.mul_rpow hR (pow_nonneg he.le _),c] at step
  refine (mul_le_mul_of_nonneg_left step
    (show 0 ≤ (G/ε^4)/(κ*ε*(a/20)) by positivity)).trans_eq ?_
  field_simp
  ring

theorem half_budget (ha : 0 < a) (hk : 0 < κ) (hG : 0 ≤ G) (hR : 0 ≤ R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {μ E : ℝ → ℝ} {s t : ℝ},
      Time.Clock μ s t (κ*ε) → μ s ≤ R*ε^51 →
      ContinuousOn E (Icc s t) → (∀ y ∈ Icc s t, 0 ≤ E y) →
      (∀ y ∈ Ico s t, ∃ v, HasDerivWithinAt E v (Ici y) y ∧
        v ≤ (G/ε^4) * rate a (μ s) (μ y) * E y) →
      E t ≤ 2 * E s := by
  let K := G/(κ*(a/20))*R^((1:ℝ)/10)
  have small : ∀ᶠ e in 𝓝 (0:ℝ), K*e^((1:ℝ)/10) < Real.log 2 :=
    (show ContinuousAt (fun e : ℝ => K*e^((1:ℝ)/10)) 0 from
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num)))).eventually_lt
      continuousAt_const (by simpa [Real.zero_rpow (by norm_num : (1:ℝ)/10 ≠ 0)] using (Real.log_pos (by norm_num : (1:ℝ) < 2)))
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε he fee
  change 0 < ε at he
  intro μ E s t h cap cont pos step
  have hs := left_mem_Icc.mpr h.ordered
  have paid := growth h ha (show 0 ≤ G/ε^4 by positivity) cont pos step
  refine paid.trans (mul_le_mul_of_nonneg_right ?_ (pos _ hs))
  exact (Real.exp_le_exp.mpr ((gain ha hk hG hR he (h.pos _ hs).le cap).trans fee.le)).trans_eq
    (Real.exp_log (by norm_num))

#print axioms additive
#print axioms growth
#print axioms gain
#print axioms half_budget
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

