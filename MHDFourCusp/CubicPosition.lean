import MHDFourCusp.OpenEndpoint

/-!
# The limiting characteristic map has a cubic critical point

We use the derivative bounds in the past to control the limiting second
label derivative of J. Three applications of the mean value estimate
give a fourth-order remainder at the critical point. The constant for
this remainder may depend on the fixed amplitude.
-/

set_option autoImplicit false
namespace MHDFourCusp.Localization.Profile
open Set Filter Topology FirstContact
noncomputable section

variable {d : Profile} {S : Set ℝ} {D δ r g ε T C a : ℝ} {U : Set (ℝ × ℝ)}
  {J X v G A J' X' v' G' A' : Scalar}

theorem PastEq.lipschitz_curvature (hp : PastEq T J X v G A J' X' v' G' A')
    (hr : d.JetRegion S D δ r g ε T U J' X' v' G' A')
    (ho : d.OpenRegion S D δ r g ε T U J X v G A) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Ioo (d.a₀-r) (d.a₀+r), ∀ y ∈ Ioo (d.a₀-r) (d.a₀+r),
      |deriv (deriv (J' T)) x - deriv (deriv (J' T)) y| ≤ K*|x-y| := by
  obtain ⟨K,hK⟩ := ho.secondBound
  have hv : Convex ℝ (d.strip δ r ε T) := (convex_Ico _ _).prod (convex_Icc _ _)
  have hl := hv.lipschitzOnWith_of_nnnorm_fderiv_le (fun p h => (hK p h).1) (fun p h => (hK p h).2)
  refine ⟨K,K.coe_nonneg,?_⟩
  intro x hx y hy
  refine le_of_tendsto ((hr.second x hx).sub (hr.second y hy)).abs ?_
  filter_upwards [Ioo_mem_nhdsLT ho.start] with t ht
  have hb := hl.dist_le_mul (t,x) ⟨Ioo_subset_Ico_self ht,Ioo_subset_Icc_self hx⟩
    (t,y) ⟨Ioo_subset_Ico_self ht,Ioo_subset_Icc_self hy⟩
  rw [hp.spacing t ht.2]
  simpa only [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg (x-y)),
    Function.uncurry_apply_pair] using hb

private theorem distance_bound {x y u : ℝ} (hy : y ∈ uIcc u x) : |y-u| ≤ |x-u| := by
  rcases mem_uIcc.mp hy with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonneg (sub_nonneg.mpr (h₁.trans h₂))]
    exact sub_le_sub_right h₂ _
  · rw [abs_of_nonpos (sub_nonpos.mpr h₂),abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    exact neg_le_neg (sub_le_sub_right h₁ _)

private theorem integrate {u x K : ℝ} {f f' : ℝ → ℝ} (hK : 0 ≤ K) (hu : f u = 0)
    (hd : ∀ y ∈ uIcc u x, HasDerivAt f (f' y) y)
    (hb : ∀ y ∈ uIcc u x, |f' y| ≤ K) :
    ∀ y ∈ uIcc u x, |f y| ≤ K * |x-u| := by
  intro y hy
  have h := (convex_uIcc (𝕜 := ℝ) u x).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hd z hz).differentiableAt)
    (fun z hz => by rw [(hd z hz).deriv, Real.norm_eq_abs]; exact hb z hz)
    left_mem_uIcc hy
  rw [hu,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
  exact distance_bound hy

namespace Cusp
variable (h : d.Cusp δ r g ε T C J X v G a)
include h

theorem derivatives (hx : d.Tracks r T J X) :
    deriv (X T) a = 0 ∧ deriv (deriv (X T)) a = 0 ∧
    deriv (deriv (deriv (X T))) a = deriv (deriv (J T)) a ∧
    0 < deriv (deriv (deriv (X T))) a := by
  have he : deriv (X T) =ᶠ[𝓝 a] J T := by
    filter_upwards [isOpen_Ioo.mem_nhds h.interior] with x hx'
    exact (hx x hx').deriv
  exact ⟨he.self_of_nhds.trans h.zero,he.deriv_eq.trans h.stationary,
    he.deriv.deriv_eq,h.positive.trans_eq he.deriv.deriv_eq.symm⟩

theorem increasing (hr : d.JetRegion S D δ r g ε T U J X v G A)
    (hx : d.Tracks r T J X) :
    StrictMonoOn (X T) (Icc (d.a₀-r) (d.a₀+r)) := by
  have hc : ContinuousOn (X T) (Icc (d.a₀-r) (d.a₀+r)) :=
    hr.base.closedX.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hb => ⟨right_mem_Icc.mpr hr.base.start.le,hb⟩)
  have hh (x : ℝ) (hi : x ∈ Ioo (d.a₀-r) (d.a₀+r)) (hne : x ≠ a) :
      0 < deriv (X T) x := by
    rw [(hx x hi).deriv]
    exact (mul_pos (div_pos d.curvature_pos (by norm_num)) (sq_pos_of_ne_zero
      (sub_ne_zero.mpr hne))).trans_le (h.spatial hr (Ioo_subset_Icc_self hi)).1
  have h₁ := h.interior.1.le
  have h₂ := h.interior.2.le
  rw [← Icc_union_Icc_eq_Icc h₁ h₂]
  refine StrictMonoOn.union ?_ ?_ (isGreatest_Icc h₁) (isLeast_Icc h₂)
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc le_rfl h₂))
    rw [interior_Icc]
    exact fun x hx' => hh x (Ioo_subset_Ioo le_rfl h₂ hx') hx'.2.ne
  · apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc h₁ le_rfl))
    rw [interior_Icc]
    exact fun x hx' => hh x (Ioo_subset_Ioo h₁ le_rfl hx') hx'.1.ne'

theorem expansion (hr : d.JetRegion S D δ r g ε T U J X v G A)
    (hx : d.Tracks r T J X) {K : ℝ} (hK : 0 ≤ K)
    (hl : ∀ x ∈ Ioo (d.a₀-r) (d.a₀+r), ∀ y ∈ Ioo (d.a₀-r) (d.a₀+r),
      |deriv (deriv (J T)) x - deriv (deriv (J T)) y| ≤ K*|x-y|)
    {b : ℝ} (hb : b ∈ Ioo (d.a₀-r) (d.a₀+r)) :
    |X T b - X T a - deriv (deriv (J T)) a / 6 * (b-a)^3| ≤ K*|b-a|^4 := by
  let m := deriv (deriv (J T)) a
  let F := fun x => X T x - X T a - m/6*(x-a)^3
  let F₁ := fun x => J T x - m/2*(x-a)^2
  let F₂ := fun x => deriv (J T) x - m*(x-a)
  let F₃ := fun x => deriv (deriv (J T)) x - m
  have hs : uIcc a b ⊆ Ioo (d.a₀-r) (d.a₀+r) := ordConnected_Ioo.uIcc_subset h.interior hb
  have hd (x : ℝ) (hi : x ∈ uIcc a b) : HasDerivAt F (F₁ x) x := by
    convert ((hx x (hs hi)).sub_const (X T a)).sub
      ((((hasDerivAt_id' x).sub_const a).pow 3).const_mul (m/6)) using 1
    unfold F₁
    norm_num
    ring
  have hd₁ (x : ℝ) (hi : x ∈ uIcc a b) : HasDerivAt F₁ (F₂ x) x := by
    convert (hr.label x (hs hi)).hasDerivAt.sub
      ((((hasDerivAt_id' x).sub_const a).pow 2).const_mul (m/2)) using 1
    unfold F₂
    norm_num
    ring
  have hd₂ (x : ℝ) (hi : x ∈ uIcc a b) : HasDerivAt F₂ (F₃ x) x := by
    have hp := (half_pos d.curvature_pos).trans_le
      (h.bending T (right_mem_Ioc.mpr hr.base.start) x (hs hi)).1
    simpa only [F₂,F₃,mul_one] using (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt.sub
      (((hasDerivAt_id' x).sub_const a).const_mul m)
  have h₃ (x : ℝ) (hi : x ∈ uIcc a b) : |F₃ x| ≤ K*|b-a| := by
    refine (hl x (hs hi) a h.interior).trans (mul_le_mul_of_nonneg_left ?_ hK)
    exact distance_bound hi
  have h₂ := integrate (by positivity) (by simp [F₂,h.stationary]) hd₂ h₃
  have h₁ := integrate (by positivity) (by simp [F₁,h.zero]) hd₁ h₂
  have h₀ := integrate (by positivity) (by simp [F]) hd h₁ b right_mem_uIcc
  convert h₀ using 1
  ring

end Cusp
end
end MHDFourCusp.Localization.Profile
