import MHDFourCusp.CubeTrace
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Remainders of the terminal jets

The derivatives are available along the terminal label curve. The
mean value inequality on a segment from the critical label raises
the order of each remainder by one. Thus the third derivative of J
gives the fourth-order remainder of X and the second derivative of
the state gives its quadratic remainder.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.TerminalTrace
open Set Filter Topology

variable {a : ℝ} {I : Set ℝ} {X J J₁ J₂ J₃ : ℝ → ℝ}

private theorem raise_order {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {K : ℝ} (n : ℕ) (hK : 0 ≤ K) (ha : f a = 0)
    (hd : ∀ᶠ x in 𝓝 a, HasDerivAt f (g x) x)
    (hg : ∀ᶠ x in 𝓝 a, ‖g x‖ ≤ K * |x-a|^n) :
    ∀ᶠ x in 𝓝 a, ‖f x‖ ≤ K * |x-a|^(n+1) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hd.and hg)
  filter_upwards [Metric.closedBall_mem_nhds a hr] with x hx
  let B := Metric.closedBall a (dist x a)
  have hh (y : ℝ) (hy : y ∈ B) := hs (Metric.closedBall_subset_closedBall
    (Metric.mem_closedBall.mp hx) hy)
  have hb (y : ℝ) (hy : y ∈ B) : ‖deriv f y‖ ≤ K * |x-a|^n := by
    have hem : |y-a| ≤ |x-a| := by
      simpa only [Real.dist_eq] using (Metric.mem_closedBall.mp hy)
    rw [(hh y hy).1.deriv]
    exact (hh y hy).2.trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hem _) hK)
  have hv := (convex_closedBall a (dist x a)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hh y hy).1.differentiableAt) hb
    (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr (le_refl _))
  rw [ha,sub_zero,Real.norm_eq_abs,mul_assoc,← pow_succ] at hv
  exact hv

private theorem initial_bound {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hI : I ∈ 𝓝 a) (hc : ContinuousOn f I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ x in 𝓝 a, ‖f x‖ ≤ K * |x-a|^0 := by
  have he := hc.continuousAt hI
  refine ⟨‖f a‖ + 1,by positivity,?_⟩
  filter_upwards [he.norm.eventually (gt_mem_nhds (lt_add_one ‖f a‖))] with x hx
  rw [pow_zero,mul_one]
  exact le_of_lt hx

theorem position (hI : I ∈ 𝓝 a)
    (hX : ∀ r ∈ I, HasDerivAt X (J r) r)
    (hJ : ∀ r ∈ I, HasDerivAt J (J₁ r) r)
    (h₁ : ∀ r ∈ I, HasDerivAt J₁ (J₂ r) r)
    (h₂ : ∀ r ∈ I, HasDerivAt J₂ (J₃ r) r)
    (hc : ContinuousOn J₃ I) (hz : J a = 0) (hs : J₁ a = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b in 𝓝 a,
      |X b - X a - J₂ a/6*(b-a)^3| ≤ K * |b-a|^4 := by
  obtain ⟨K,hK,hb⟩ := initial_bound hI hc
  let m := J₂ a
  let F₃ := fun x => J₂ x - m
  let F₂ := fun x => J₁ x - m * (x-a)
  let F₁ := fun x => J x - m/2 * (x-a)^2
  let F := fun x => X x - X a - m/6 * (x-a)^3
  have hd₃ : ∀ᶠ x in 𝓝 a, HasDerivAt F₃ (J₃ x) x := by
    filter_upwards [hI] with x hx
    exact (h₂ x hx).sub_const m
  have hd₂ : ∀ᶠ x in 𝓝 a, HasDerivAt F₂ (F₃ x) x := by
    filter_upwards [hI] with x hx
    simpa only [F₂,F₃,mul_one] using
      (h₁ x hx).sub (((hasDerivAt_id' x).sub_const a).const_mul m)
  have hd₁ : ∀ᶠ x in 𝓝 a, HasDerivAt F₁ (F₂ x) x := by
    filter_upwards [hI] with x hx
    convert (hJ x hx).sub ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul (m/2)) using 1
    unfold F₂
    norm_num
    ring
  have hd : ∀ᶠ x in 𝓝 a, HasDerivAt F (F₁ x) x := by
    filter_upwards [hI] with x hx
    convert ((hX x hx).sub_const (X a)).sub
      ((((hasDerivAt_id' x).sub_const a).pow 3).const_mul (m/6)) using 1
    unfold F₁
    norm_num
    ring
  have h₃ := raise_order 0 hK (by simp [F₃,m]) hd₃ hb
  have h₂' := raise_order 1 hK (by simp [F₂,hs]) hd₂ h₃
  have h₁' := raise_order 2 hK (by simp [F₁,hz]) hd₁ h₂'
  refine ⟨K,hK,?_⟩
  simpa only [Real.norm_eq_abs] using raise_order 3 hK (by simp [F]) hd h₁'

theorem state_remainder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Z Z₁ Z₂ : ℝ → E} (hI : I ∈ 𝓝 a)
    (hZ : ∀ r ∈ I, HasDerivAt Z (Z₁ r) r)
    (hd : ∀ r ∈ I, HasDerivAt Z₁ (Z₂ r) r)
    (he : ContinuousOn Z₂ I) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ b in 𝓝 a,
      ‖Z b - Z a - (b-a) • Z₁ a‖ ≤ K * |b-a|^2 := by
  obtain ⟨K,hK,hb⟩ := initial_bound hI he
  let G₁ := fun x => Z₁ x - Z₁ a
  let G := fun x => Z x - Z a - (x-a) • Z₁ a
  have hd₁ : ∀ᶠ x in 𝓝 a, HasDerivAt G₁ (Z₂ x) x := by
    filter_upwards [hI] with x hx
    exact (hd x hx).sub_const _
  have hd₀ : ∀ᶠ x in 𝓝 a, HasDerivAt G (G₁ x) x := by
    filter_upwards [hI] with x hx
    have hs := ((hasDerivAt_id' x).sub_const a).smul_const (Z₁ a)
    rw [one_smul] at hs
    exact ((hZ x hx).sub_const (Z a)).sub hs
  have h₁ := raise_order 0 hK (by simp [G₁]) hd₁ hb
  exact ⟨K,hK,raise_order 1 hK (by simp [G]) hd₀ h₁⟩

end MHDFourCusp.MHD.PressureWord.TerminalTrace
end
