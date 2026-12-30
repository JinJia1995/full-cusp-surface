import MHDFourCusp.PlaneEndpoint

/-!
# A two-sided estimate at the singular endpoint

The characteristic spacing is comparable to ε(T−t)+(b−a)². Here a is
the terminal label and b is any label in the fixed strip. The coefficient
in the quadratic estimate is obtained by two mean value theorems. This
only uses the first two label derivatives in the interior.
-/

set_option autoImplicit false
namespace MHDFourCusp.Localization.Profile
open Set Filter Topology FirstContact
noncomputable section

private theorem stationary_mvt {L R a b : ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f (Icc L R)) (hd : ∀ x ∈ Ioo L R, DifferentiableAt ℝ f x)
    (hd' : ∀ x ∈ Ioo L R, DifferentiableAt ℝ (deriv f) x)
    (ha : a ∈ Ioo L R) (hb : b ∈ Icc L R) (hz : f a = 0) (hz' : deriv f a = 0) :
    ∃ c ∈ Ioo L R, f b = deriv (deriv f) c / 2 * (b-a)^2 := by
  have slope (x : ℝ) (hx : x ∈ Ioo L R) (hne : x ≠ a) :
      ∃ c ∈ Ioo L R, deriv f x = deriv (deriv f) c * (x-a) := by
    have ht : ContinuousOn (deriv f) (Ioo L R) :=
      fun y hy => (hd' y hy).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (deriv f) (Ioo L R) :=
      fun y hy => (hd' y hy).differentiableWithinAt
    rcases lt_or_gt_of_ne hne with h|h
    · have hi := Ioo_subset_Ioo hx.1.le ha.2.le
      obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope (deriv f) h
        (ht.mono (Icc_subset_Ioo hx.1 ha.2)) (hdiff.mono hi)
      refine ⟨c,hi hc',?_⟩
      rw [hz'] at he
      linarith only [(eq_div_iff (sub_pos.mpr h).ne').mp he]
    · have hi := Ioo_subset_Ioo ha.1.le hx.2.le
      obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope (deriv f) h
        (ht.mono (Icc_subset_Ioo ha.1 hx.2)) (hdiff.mono hi)
      refine ⟨c,hi hc',?_⟩
      rw [hz',sub_zero] at he
      exact ((eq_div_iff (sub_pos.mpr h).ne').mp he).symm
  let p := fun x => (x-a)^2
  have hp (x : ℝ) : HasDerivAt p (2*(x-a)) x := by
    simpa [p] using (((hasDerivAt_id' x).sub_const a).pow 2)
  have h₁ : ContinuousOn p (Icc L R) :=
    fun y _ => (hp y).continuousAt.continuousWithinAt
  have h₂ : DifferentiableOn ℝ p (Ioo L R) :=
    fun y _ => (hp y).differentiableAt.differentiableWithinAt
  have h₃ : DifferentiableOn ℝ f (Ioo L R) :=
    fun y hy => (hd y hy).differentiableWithinAt
  have reduce (x : ℝ) (hx : x ∈ Ioo L R) (hne : x ≠ a)
      (he : (b-a)^2 * deriv f x = f b * (2*(x-a))) :
      ∃ c ∈ Ioo L R, f b = deriv (deriv f) c / 2 * (b-a)^2 := by
    obtain ⟨c,hc',hs⟩ := slope x hx hne
    rw [hs] at he
    refine ⟨c,hc',mul_right_cancel₀ (sub_ne_zero.mpr hne) ?_⟩
    linarith only [he]
  rcases lt_trichotomy b a with h|h|h
  · have hi := Ioo_subset_Ioo hb.1 ha.2.le
    have hj := Icc_subset_Icc hb.1 ha.2.le
    obtain ⟨x,hx,he⟩ := exists_ratio_deriv_eq_ratio_slope f h (hc.mono hj) (h₃.mono hi)
      p (h₁.mono hj) (h₂.mono hi)
    refine reduce x (hi hx) hx.2.ne ?_
    rw [(hp x).deriv,hz] at he
    unfold p at he
    linarith only [he]
  · exact ⟨a,ha,by simp [h,hz]⟩
  · have hi := Ioo_subset_Ioo ha.1.le hb.2
    have hj := Icc_subset_Icc ha.1.le hb.2
    obtain ⟨x,hx,he⟩ := exists_ratio_deriv_eq_ratio_slope f h (hc.mono hj) (h₃.mono hi)
      p (h₁.mono hj) (h₂.mono hi)
    refine reduce x (hi hx) hx.1.ne' ?_
    rw [(hp x).deriv,hz] at he
    unfold p at he
    linarith only [he]

namespace Cusp

variable {d : Profile} {S : Set ℝ} {D δ r g ε T C a : ℝ} {U : Set (ℝ × ℝ)}
  {J X v G A : Scalar} (h : d.Cusp δ r g ε T C J X v G a)
include h

theorem spatial (hr : d.JetRegion S D δ r g ε T U J X v G A)
    {b : ℝ} (hb : b ∈ Icc (d.a₀-r) (d.a₀+r)) :
    d.curvature/4*(b-a)^2 ≤ J T b ∧ J T b ≤ 3*d.curvature/4*(b-a)^2 := by
  have hh := h.bending T (right_mem_Ioc.mpr hr.base.start)
  have hd (x : ℝ) (hx : x ∈ Ioo (d.a₀-r) (d.a₀+r)) :=
    differentiableAt_of_deriv_ne_zero ((half_pos d.curvature_pos).trans_le (hh x hx).1).ne'
  obtain ⟨c,hc,he⟩ := stationary_mvt (hr.base.slice (right_mem_Icc.mpr hr.base.start.le))
    hr.label hd h.interior hb h.zero h.stationary
  rw [he]
  constructor <;> apply mul_le_mul_of_nonneg_right _ (sq_nonneg _) <;>
    linarith only [(hh c hc).1,(hh c hc).2]

theorem temporal (hr : d.JetRegion S D δ r g ε T U J X v G A)
    {t b : ℝ} (ht : t ∈ Icc (d.time ε-δ) T) (hb : b ∈ Icc (d.a₀-r) (d.a₀+r)) :
    ε*d.k/2*(T-t) ≤ J t b - J T b ∧ J t b - J T b ≤ 3*ε*d.k/2*(T-t) := by
  have hi (x : ℝ) (hx : x ∈ Ioo (d.a₀-r) (d.a₀+r)) :
      ε*d.k/2*(T-t) ≤ J t x - J T x ∧ J t x - J T x ≤ 3*ε*d.k/2*(T-t) := by
    rcases ht.2.eq_or_lt with rfl|hlt
    · simp
    have hj := Ioo_subset_Ioo ht.1 (le_refl T)
    obtain ⟨s,hs,he⟩ := exists_deriv_eq_slope (fun u => J u x) hlt
      ((hr.base.vertical (Ioo_subset_Icc_self hx)).mono (Icc_subset_Icc ht.1 le_rfl))
      (fun u hu => (hr.jets u (hj hu) x hx).ode.differentiableAt.differentiableWithinAt)
    have hh := h.compression s (hj hs) x hx
    have hp := sub_pos.mpr hlt
    have hdiff := (eq_div_iff hp.ne').mp he
    constructor
    · linarith only [hdiff,mul_le_mul_of_nonneg_right hh.1 hp.le]
    · linarith only [hdiff,mul_le_mul_of_nonneg_right hh.2 hp.le]
  haveI : NeBot (𝓝[Ioo (d.a₀-r) (d.a₀+r)] b) := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_Ioo (h.interior.1.trans h.interior.2).ne]
    exact hb
  have hc := (hr.base.slice ht).sub (hr.base.slice (right_mem_Icc.mpr hr.base.start.le))
  have hu := ((hc _ hb).mono Ioo_subset_Icc_self).tendsto
  exact ⟨ge_of_tendsto hu (eventually_mem_nhdsWithin.mono fun x hx => (hi x hx).1),
    le_of_tendsto hu (eventually_mem_nhdsWithin.mono fun x hx => (hi x hx).2)⟩

/-- A two-sided estimate on the closed rectangle. Both constants are
determined by the leading compression alone. -/
theorem quadratic (hr : d.JetRegion S D δ r g ε T U J X v G A) (he : 0 < ε)
    {t b : ℝ} (ht : t ∈ Icc (d.time ε-δ) T) (hb : b ∈ Icc (d.a₀-r) (d.a₀+r)) :
    min (d.k/2) (d.curvature/4) * (ε*(T-t)+(b-a)^2) ≤ J t b ∧
    J t b ≤ max (3*d.k/2) (3*d.curvature/4) * (ε*(T-t)+(b-a)^2) := by
  have h₁ := h.spatial hr hb
  have h₂ := h.temporal hr ht hb
  have hp := mul_nonneg he.le (sub_nonneg.mpr ht.2)
  have hq := sq_nonneg (b-a)
  constructor
  · linarith only [h₁.1,h₂.1,
      mul_le_mul_of_nonneg_right (min_le_left (d.k/2) (d.curvature/4)) hp,
      mul_le_mul_of_nonneg_right (min_le_right (d.k/2) (d.curvature/4)) hq]
  · linarith only [h₁.2,h₂.2,
      mul_le_mul_of_nonneg_right (le_max_left (3*d.k/2) (3*d.curvature/4)) hp,
      mul_le_mul_of_nonneg_right (le_max_right (3*d.k/2) (3*d.curvature/4)) hq]

/-- Any sequence with vanishing spacing approaches the same endpoint. -/
theorem converge {ι : Type*} {l : Filter ι} {t b : ι → ℝ}
    (hr : d.JetRegion S D δ r g ε T U J X v G A) (he : 0 < ε)
    (ht : ∀ᶠ n in l, t n ∈ Icc (d.time ε-δ) T)
    (hb : ∀ᶠ n in l, b n ∈ Icc (d.a₀-r) (d.a₀+r))
    (hj : Tendsto (fun n => J (t n) (b n)) l (𝓝 0)) :
    Tendsto t l (𝓝 T) ∧ Tendsto b l (𝓝 a) := by
  let c := min (d.k/2) (d.curvature/4)
  have hc : 0 < c := lt_min (half_pos d.k_pos)
    (div_pos d.curvature_pos (by norm_num))
  have hq : Tendsto (fun n => ε*(T-t n)+(b n-a)^2) l (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (show Tendsto (fun n => J (t n) (b n) / c) l (𝓝 0) by
      simpa only [zero_div] using hj.div_const c)
    · filter_upwards [ht] with n hn
      exact add_nonneg (mul_nonneg he.le (sub_nonneg.mpr hn.2)) (sq_nonneg _)
    · filter_upwards [ht,hb] with n hn hm
      exact (le_div_iff₀' hc).mpr (h.quadratic hr he hn hm).1
  have ht' : Tendsto (fun n => ε*(T-t n)) l (𝓝 0) := by
    refine squeeze_zero' ?_ (Eventually.of_forall fun n =>
      le_add_of_nonneg_right (sq_nonneg (b n-a))) hq
    filter_upwards [ht] with n hn
    exact mul_nonneg he.le (sub_nonneg.mpr hn.2)
  have hb' : Tendsto (fun n => (b n-a)^2) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => sq_nonneg _) ?_ hq
    filter_upwards [ht] with n hn
    exact le_add_of_nonneg_left (mul_nonneg he.le (sub_nonneg.mpr hn.2))
  constructor
  · have hh := (ht'.div_const ε).const_sub T
    simpa only [mul_div_cancel_left₀ _ he.ne',sub_sub_cancel,zero_div,sub_zero] using hh
  · apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.sqrt_sq_eq_abs,Real.sqrt_zero,Real.dist_eq] using hb'.sqrt

end Cusp
end
end MHDFourCusp.Localization.Profile
