import MHDFourCusp.GeneralProfile
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Uniform nondegenerate minima

We need a quantitative quadratic lower bound simultaneous in the field
and the smooth profile. Pointwise Taylor remainders need not be uniform.
We bound the second derivative in a uniform tube, apply the mean value
theorem twice and handle the complement by compactness.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Set Topology
open scoped ContDiff

variable {A : Type*} [TopologicalSpace A] {P : A → ℝ → ℝ} {a τ : A → ℝ}

theorem minimizing_label_continuous {S : Set ℝ} (hS : IsCompact S)
    (hc : Continuous fun z : A × ℝ => P z.1 z.2)
    (hm : ∀ q, Localization.Minimum (P q) (a q) (τ q)) (ha : ∀ q, a q ∈ S) :
    Continuous a := by
  rw [continuous_iff_continuousAt]
  intro q
  rw [ContinuousAt, tendsto_def]
  intro V hV
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hV
  have h : ∀ᶠ p in 𝓝 q, ∀ x ∈ S \ U, P p (a q) < P p x := by
    apply (hS.diff ho).eventually_forall_of_forall_eventually
      (P := fun p x => P p (a q) < P p x)
    intro x hx
    have hc' : Continuous (fun z : A × ℝ => P z.1 (a q)) :=
      hc.comp (continuous_fst.prodMk continuous_const)
    exact hc'.continuousAt.eventually_lt hc.continuousAt
      ((hm q).strict x (fun he => hx.2 (he.symm ▸ hu)))
  filter_upwards [h] with p hp
  apply hU
  by_contra hn
  have hs := hp (a p) ⟨ha p,hn⟩
  exact hs.asymm ((hm p).strict (a q) (fun he => hn (he ▸ hu)))

theorem uniform_positive {f : A → ℝ} {K : Set A}
    (hk : IsCompact K) (hf : ContinuousOn f K) (hp : ∀ x ∈ K, 0 < f x) :
    ∃ c > (0:ℝ), ∀ x ∈ K, c ≤ f x := by
  rcases K.eq_empty_or_nonempty with he|hne
  · exact ⟨1,one_pos,by simp [he]⟩
  obtain ⟨x,hx,h⟩ := hk.exists_isMinOn hne hf
  exact ⟨f x,hp x hx,fun _ hy => h hy⟩

private theorem local_quadratic {f : ℝ → ℝ} {x₀ t r d : ℝ}
    (hm : Localization.Minimum f x₀ t) (hr : 0 < r) (hd : 0 < d)
    (hcurv : ∀ x, |x-x₀| ≤ r → d ≤ deriv (deriv f) x)
    {x : ℝ} (hx : |x-x₀| ≤ r) : d/4 * (x-x₀)^2 ≤ f x - f x₀ := by
  let m := (x₀+x)/2
  let I := Icc (x₀-r) (x₀+r)
  have hc := (contDiff_infty_iff_deriv.mp hm.smooth).2
  have hdiff := hm.smooth.differentiable (by simp)
  have h₀ : x₀ ∈ I := ⟨by linarith, by linarith⟩
  have hs := abs_le.mp hx
  have hlow : ∀ y ∈ interior I, d ≤ deriv (deriv f) y := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := interior_subset hy
    exact hcurv _ (abs_le.mpr ⟨by linarith,by linarith⟩)
  have hinc := (convex_Icc (x₀-r) (x₀+r)).mul_sub_le_image_sub_of_le_deriv
    hc.continuous.continuousOn (hc.differentiable (by simp)).differentiableOn hlow
  have hmin : f x₀ ≤ f m := by
    rcases eq_or_ne m x₀ with he|he
    · rw [he]
    · exact (hm.strict m he).le
  rcases le_total x₀ x with h|h
  · have h₁ : x₀ ≤ m := by unfold m; linarith only [h]
    have h₂ : m ≤ x := by unfold m; linarith only [h]
    have hb : ∀ y ∈ interior (Icc m x), d*(m-x₀) ≤ deriv f y := by
      intro y hy
      obtain ⟨hmy,hyx⟩ := interior_subset hy
      have hyI : y ∈ I := ⟨by linarith,by linarith⟩
      have he := hinc _ h₀ _ hyI (h₁.trans hmy)
      rw [hm.critical,sub_zero] at he
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hmy x₀) hd.le).trans he
    have he := (convex_Icc m x).mul_sub_le_image_sub_of_le_deriv
      hm.smooth.continuous.continuousOn hdiff.differentiableOn hb
      m (left_mem_Icc.mpr h₂) x (right_mem_Icc.mpr h₂) h₂
    rw [show d/4*(x-x₀)^2 = d*(m-x₀)*(x-m) by unfold m;ring]
    exact he.trans (sub_le_sub_left hmin _)
  · have h₁ : m ≤ x₀ := by unfold m; linarith only [h]
    have h₂ : x ≤ m := by unfold m; linarith only [h]
    have hb : ∀ y ∈ interior (Icc x m), deriv f y ≤ d*(m-x₀) := by
      intro y hy
      obtain ⟨hxy,hym⟩ := interior_subset hy
      have hyI : y ∈ I := ⟨by linarith,by linarith⟩
      have he := hinc _ hyI _ h₀ (hym.trans h₁)
      rw [hm.critical] at he
      linarith only [he,mul_le_mul_of_nonneg_left hym hd.le]
    have he := (convex_Icc x m).image_sub_le_mul_sub_of_deriv_le
      hm.smooth.continuous.continuousOn hdiff.differentiableOn hb
      x (left_mem_Icc.mpr h₂) m (right_mem_Icc.mpr h₂) h₂
    rw [show d/4*(x-x₀)^2 = -(d*(m-x₀)*(m-x)) by unfold m;ring]
    linarith only [he,hmin]

variable [CompactSpace A]

theorem uniform_curvature (ha : Continuous a)
    (hc : Continuous fun z : A × ℝ => deriv (deriv (P z.1)) z.2)
    (hp : ∀ q, 0 < deriv (deriv (P q)) (a q)) :
    ∃ d r : ℝ, 0 < d ∧ 0 < r ∧ ∀ q x, |x-a q| ≤ r → d ≤ deriv (deriv (P q)) x := by
  have hh : Continuous fun z : ℝ × A => deriv (deriv (P z.2)) (a z.2 + z.1) :=
    hc.comp (continuous_snd.prodMk ((ha.comp continuous_snd).add continuous_fst))
  obtain ⟨d,hd,hl⟩ := uniform_positive isCompact_univ
    (hc.comp (continuous_id.prodMk ha)).continuousOn (fun x _ => hp x)
  have h : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q ∈ (univ : Set A),
      d/2 < deriv (deriv (P q)) (a q + t) := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun t q => d/2 < deriv (deriv (P q)) (a q + t))
    intro q _
    apply continuousAt_const.eventually_lt hh.continuousAt
    simp only [add_zero]
    exact lt_of_lt_of_le (by linarith only [hd]) (hl q (mem_univ _))
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp h
  refine ⟨d/2,r,by positivity,hr,?_⟩
  intro q x hx
  have hm : x-a q ∈ Metric.closedBall (0:ℝ) r := by
    rwa [Metric.mem_closedBall,Real.dist_eq,sub_zero]
  simpa only [← add_sub_assoc,add_sub_cancel_left] using (he hm q (mem_univ _)).le

theorem uniform_quadratic {S : Set ℝ} (hs : IsCompact S)
    (ha : Continuous a) (ht : Continuous τ)
    (hc : Continuous fun z : A × ℝ => P z.1 z.2)
    (h₂ : Continuous fun z : A × ℝ => deriv (deriv (P z.1)) z.2)
    (hm : ∀ q, Localization.Minimum (P q) (a q) (τ q)) :
    ∃ η > (0:ℝ), ∀ q, ∀ x ∈ S, η*|x-a q|^2 ≤ 1 + τ q*P q x := by
  obtain ⟨d,r,hd,hr,hb⟩ := uniform_curvature ha h₂ (fun q => (hm q).curvature)
  obtain ⟨t,ht₀,ht₁⟩ := uniform_positive isCompact_univ ht.continuousOn
    (fun q _ => (hm q).time_pos)
  let K := (univ : Set A) ×ˢ S ∩ {z : A × ℝ | r ≤ |z.2-a z.1|}
  have hK : IsCompact K :=
    (isCompact_univ.prod hs).inter_right
      (isClosed_le continuous_const (continuous_snd.sub (ha.comp continuous_fst)).abs)
  let f := fun z : A × ℝ => (1 + τ z.1*P z.1 z.2) / |z.2-a z.1|^2
  have hn (z : A × ℝ) (hz : z ∈ K) : 0 < |z.2-a z.1| := hr.trans_le hz.2
  have hf : ContinuousOn f K :=
    (continuous_const.add ((ht.comp continuous_fst).mul hc)).continuousOn.div
      (((continuous_snd.sub (ha.comp continuous_fst)).abs.pow 2).continuousOn)
      (fun z hz => (pow_pos (hn z hz) 2).ne')
  have hp : ∀ z ∈ K, 0 < f z := by
    intro z hz
    apply div_pos _ (pow_pos (hn z hz) 2)
    have h := hm z.1
    have hx : z.2 ≠ a z.1 := sub_ne_zero.mp (abs_pos.mp (hn z hz))
    linarith only [h.normalized,mul_lt_mul_of_pos_left (h.strict _ hx) h.time_pos]
  obtain ⟨B,hB,hB'⟩ := uniform_positive hK hf hp
  refine ⟨min B (t*(d/4)),lt_min hB (by positivity),?_⟩
  intro q x hx
  rcases le_total r |x-a q| with h|h
  · have hz : (q,x) ∈ K := ⟨⟨mem_univ _,hx⟩,h⟩
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
      ((le_div_iff₀ (pow_pos (hn _ hz) 2)).mp (hB' _ hz))
  · have hl := local_quadratic (hm q) hr hd (hb q) h
    rw [sq_abs]
    calc
      _ ≤ (t*(d/4))*(x-a q)^2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      _ = t*(d/4*(x-a q)^2) := mul_assoc _ _ _
      _ ≤ τ q*(P q x - P q (a q)) :=
        mul_le_mul (ht₁ q (mem_univ _)) hl (by positivity) (hm q).time_pos.le
      _ = _ := by rw [mul_sub,(hm q).normalized];ring

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.minimizing_label_continuous
#print axioms MHDFourCusp.MHD.General.uniform_curvature
#print axioms MHDFourCusp.MHD.General.uniform_quadratic
