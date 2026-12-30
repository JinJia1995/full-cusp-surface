import MHDFourCusp.ClockVariationLaw

/-!
# Comparing two pressure spacing derivatives at the same point

After dividing the pressure equation by pressure, only the second
derivatives of pressure itself require a weight on the first jet
difference. The other second derivatives enter through differences.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open MHD Filter Topology
open scoped ContDiff

def coefficients (w : Jet) := (scale w, quadratic w, transport w)

theorem smooth {a : Jet} (hp : a.1 p ≠ 0) (hx : a.2 0 p ≠ 0) :
    ContDiffAt ℝ 1 coefficients a := by
  have hid : ContDiffAt ℝ 1 (fun w : Jet => w) a := contDiffAt_id
  have hv (k : Slot) := contDiffAt_pi.mp hid.fst k
  have hd (j : Fin 3) (k : Slot) := contDiffAt_pi.mp (contDiffAt_pi.mp hid.snd j) k
  have hs : ContDiffAt ℝ 1 speed a :=
    (ContDiffAt.sum fun j _ => ((hv (v j)).mul (hd j p)).add
      ((contDiffAt_const.mul (hv p)).mul (hd j (v j)))).div (hd 0 p) hx
  have hq : ContDiffAt ℝ 1 quadratic a :=
    (ContDiffAt.sum fun j _ => ((hd 0 (v j)).mul (hd j p)).add
      ((contDiffAt_const.mul (hd 0 p)).mul (hd j (v j)))).div (hv p) hp
  have ht : ContDiffAt ℝ 1 transport a := by
    apply contDiffAt_pi.mpr
    intro j
    by_cases hj : j = 0
    · simp only [transport,if_pos hj]
      exact ((hv (v j)).sub hs).div (hv p) hp
    · simp only [transport,if_neg hj,sub_zero]
      exact (hv (v j)).div (hv p) hp
  exact (((hd 0 p).pow 2).div (hv p) hp).prodMk (hq.prodMk ht)

structure Control (a : Jet) (r M : ℝ) : Prop where
  radius : 0 < r
  pos : 0 < M
  bound : ∀ w, dist w a < r → 1 ≤ M * |scale w| ∧ ∀ j, |transport w j| ≤ M
  variation : ∀ w z, dist w a < r → dist z a < r →
    |scale w - scale z| ≤ M * dist w z ∧
    |quadratic w - quadratic z| ≤ M * dist w z ∧
    ∀ j, |transport w j - transport z j| ≤ M * dist w z

theorem control {a : Jet} (hp : a.1 p ≠ 0) (hx : a.2 0 p ≠ 0) :
    ∃ r M, Control a r M := by
  have h := smooth hp hx
  obtain ⟨K,S,hS,hl⟩ := h.exists_lipschitzOnWith
  have h₀ : 0 < |scale a| := abs_pos.mpr (div_ne_zero (pow_ne_zero 2 hx) hp)
  have h₁ : ∀ᶠ w in 𝓝 a, |scale a|/2 < |scale w| :=
    continuousAt_const.eventually_lt h.continuousAt.fst.abs (half_lt_self h₀)
  have h₂ : ∀ᶠ w in 𝓝 a, ‖transport w‖ < ‖transport a‖ + 1 :=
    h.continuousAt.snd.snd.norm.eventually_lt continuousAt_const (lt_add_one _)
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp
    ((eventually_mem_set.mpr hS).and (h₁.and h₂))
  let M := max (K : ℝ) (max (2 / |scale a|) (‖transport a‖ + 1))
  have hk : (K : ℝ) ≤ M := le_max_left _ _
  have hm : 2 / |scale a| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have ht : ‖transport a‖ + 1 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM : 0 < M := (div_pos two_pos h₀).trans_le hm
  refine ⟨r,M,hr,hM,?_,?_⟩
  · intro w hw
    obtain ⟨_,hs,hb⟩ := ha hw
    refine ⟨?_,fun j => ?_⟩
    · calc
        1 = 2 / |scale a| * (|scale a|/2) := by field_simp
        _ ≤ _ := mul_le_mul hm hs.le (half_pos h₀).le hM.le
    simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (transport w) j).trans
      (hb.le.trans ht)
  intro w z hw hz
  have he := (hl.dist_le_mul w (ha hw).1 z (ha hz).1).trans
    (mul_le_mul_of_nonneg_right hk dist_nonneg)
  simp only [coefficients,Prod.dist_eq,max_le_iff,Real.dist_eq] at he
  refine ⟨he.1,he.2.1,fun j => ?_⟩
  simpa only [Real.dist_eq] using
    (dist_le_pi_dist (transport w) (transport z) j).trans he.2.2

variable {a w z : Jet} {r M A B ε σ T V : ℝ} {Q R : Columns}

def cost (σ M A B : ℝ) := M * (|σ| * (M + 3*(2*M + |gamma|)) + M*B) * A

theorem cost_pos (σ : ℝ) (hM : 0 < M) (hA : 0 < A) (hB : 0 < B) :
    0 < cost σ M A B := by unfold cost; positivity

theorem second_difference (hM : 0 < M)
    (ht : ∀ j, |transport w j| ≤ M)
    (hc : ∀ j, |transport w j - transport z j| ≤ M * dist w z)
    (hp : ∀ j, dist w z * |Q j p| ≤ A * ε^2)
    (hq : ∀ j k, |R j k - Q j k| ≤ A * ε^2) :
    |(∑ j, (transport w j * R j p + gamma * R j (v j))) -
      (∑ j, (transport z j * Q j p + gamma * Q j (v j)))| ≤
      3 * (2*M + |gamma|) * A * ε^2 := by
  have hi (j : Fin 3) :
      |(transport w j * R j p + gamma * R j (v j)) -
       (transport z j * Q j p + gamma * Q j (v j))| ≤ (2*M + |gamma|) * A * ε^2 := by
    rw [show (transport w j * R j p + gamma * R j (v j)) -
        (transport z j * Q j p + gamma * Q j (v j)) =
        transport w j * (R j p - Q j p) + (transport w j - transport z j) * Q j p +
        gamma * (R j (v j) - Q j (v j)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    have h₁ := mul_le_mul (ht j) (hq j p) (abs_nonneg _) hM.le
    have h₂ := mul_le_mul_of_nonneg_right (hc j) (abs_nonneg (Q j p))
    rw [mul_assoc] at h₂
    have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (hp j) hM.le)
    refine (add_le_add (add_le_add h₁ h₃)
      (mul_le_mul_of_nonneg_left (hq j (v j)) (abs_nonneg gamma))).trans_eq ?_
    ring
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun j _ => hi j)).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- The large reference tensor is used only in the pressure slots in hp. -/
theorem compare (h : Control a r M) (he : 0 < ε) (he' : ε ≤ 1)
    (hw : dist w a < r) (hz : dist z a < r) (hv : Law ε σ w R V)
    (ht : Law ε σ z Q T) (hb : |T| ≤ B)
    (hd : dist w z ≤ A * ε^2)
    (hp : ∀ j, dist w z * |Q j p| ≤ A * ε^2)
    (hq : ∀ j k, |R j k - Q j k| ≤ A * ε^2) :
    |V - T| ≤ cost σ M A B * ε^2 := by
  obtain ⟨hi,hm⟩ := h.bound w hw
  obtain ⟨hs,hb',hc⟩ := h.variation w z hw hz
  have hq' := second_difference h.pos hm hc hp hq
  have h₀ := mul_le_mul_of_nonneg_left hd h.pos.le
  have h₁ := mul_le_mul (hs.trans h₀) hb (abs_nonneg _) ((abs_nonneg _).trans (hs.trans h₀))
  have h₂ := (mul_le_of_le_one_left (abs_nonneg (quadratic w - quadratic z)) he').trans
    (hb'.trans h₀)
  have h₃ : |scale w * (V - T)| ≤
      (|σ| * (M + 3*(2*M + |gamma|)) + M*B) * A * ε^2 := by
    rw [show scale w * (V - T) = scale w * V - scale z * T - (scale w - scale z) * T by ring,
      hv,ht,← mul_sub,add_sub_add_comm,← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul (scale w - scale z)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg σ)) h₁).trans ?_
    rw [abs_mul,abs_of_pos he]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add h₂ hq')
      (abs_nonneg σ)) _).trans_eq (by ring)
  refine (le_mul_of_one_le_left (abs_nonneg (V - T)) hi).trans ?_
  rw [mul_assoc,← abs_mul]
  exact (mul_le_mul_of_nonneg_left h₃ h.pos.le).trans_eq (by unfold cost; ring)

end MHDFourCusp.Terminal.ClockVariation
end
