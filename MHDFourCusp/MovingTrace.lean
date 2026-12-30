import MHDFourCusp.PressureChange

/-!
# Following the center of a pressure strip at the last time

Only a Lipschitz estimate at the last point is used for the moving
label. The label derivative of the scalar being followed vanishes
there. A mean value estimate therefore removes the motion of the label
from the incoming time derivative.
-/
set_option autoImplicit false
namespace MHDFourCusp.MHD.Pressure
open PlaneEquations Set Filter Cusp.FromGraph
open scoped Topology
noncomputable section

theorem along_zero {F : ℝ → ℝ → ℝ} {A : ℝ → ℝ} {b T s r L d : ℝ}
    (hs : s < T) (hr : 0 < r) (hl : 0 < L) (ha : A T = b)
    (hm : ∀ᶠ t in 𝓝[<] T, |A t - b| ≤ L*(T-t))
    (hx : ∀ t ∈ Ioo s T, ∀ x ∈ Icc (b-r) (b+r), DifferentiableAt ℝ (F t) x)
    (hz : Tendsto (fun p : Point => deriv (F p.1) p.2)
      (𝓝[Ioo s T ×ˢ Icc (b-r) (b+r)] (T,b)) (𝓝 0))
    (ht : HasDerivWithinAt (fun t => F t b) d (Iic T) T) :
    HasDerivWithinAt (fun t => F t (A t)) d (Iic T) T := by
  have htl : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have hal : Tendsto A (𝓝[<] T) (𝓝 b) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have lim := ((htl.const_sub T).const_mul L)
    rw [sub_self,mul_zero] at lim
    exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      (hm.mono fun t h => by simpa [Real.dist_eq] using h) lim
  have he : Tendsto (fun t => (F t (A t) - F t b)/(t-T)) (𝓝[<] T) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.tendsto_nhdsWithin_nhds.mp hz (ε/(2*L)) (by positivity)
    have hnear := hal.eventually (Icc_mem_nhds (sub_lt_self b hr) (lt_add_of_pos_right b hr))
    filter_upwards [Ioo_mem_nhdsLT hs, hm,hnear,Metric.tendsto_nhds.mp htl δ hδ,
      Metric.tendsto_nhds.mp hal δ hδ] with t ht hAt hnear' hdt hda
    have hb : b ∈ Icc (b-r) (b+r) :=
      ⟨sub_le_self _ hr.le,le_add_of_nonneg_right hr.le⟩
    have rate (z : ℝ) (h : z ∈ Icc (b-r) (b+r)) (hdz : dist z b < δ) :
        |deriv (F t) z| ≤ ε/(2*L) := by
      have k := hd (show (t,z) ∈ Ioo s T ×ˢ Icc (b-r) (b+r) from ⟨ht,h⟩)
        (by rw [Prod.dist_eq];exact max_lt hdt hdz)
      simpa [Real.dist_eq] using k.le

    have ck := (convex_Icc (b-r) (b+r)).inter (convex_ball b δ)
    have hh := ck.norm_image_sub_le_of_norm_deriv_le (f := F t) (C := ε/(2*L))
      (fun x hx' => hx t ht x hx'.1)
      (fun x hx' => by rw [Real.norm_eq_abs]; exact rate x hx'.1 hx'.2)
      (show b ∈ Icc (b-r) (b+r) ∩ Metric.ball b δ from ⟨hb,Metric.mem_ball_self hδ⟩)
      (show A t ∈ Icc (b-r) (b+r) ∩ Metric.ball b δ from ⟨hnear',hda⟩)
    simp only [Real.norm_eq_abs] at hh
    rw [Real.dist_eq,sub_zero,abs_div,abs_of_neg (sub_neg.mpr ht.2),neg_sub,
      div_lt_iff₀ (sub_pos.mpr ht.2)]
    calc
      _ ≤ ε/(2*L) * (L*(T-t)) :=
        hh.trans (mul_le_mul_of_nonneg_left hAt (by positivity))
      _ = ε/2 * (T-t) := by field_simp; ring
      _ < ε * (T-t) := mul_lt_mul_of_pos_right (half_lt_self hε) (sub_pos.mpr ht.2)
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Iic T \ {T} = Iio T by ext x; simp [lt_iff_le_and_ne]] at ht ⊢
  have k := he.add ht
  rw [zero_add] at k
  apply k.congr'
  filter_upwards with t
  simp only [slope_def_field,ha]
  rw [← add_div]
  ring

namespace Strip
variable {f : Scalar} {b T s r L d : ℝ} (h : Strip f (Icc s T) b r)
include h

theorem follow {F : ℝ → ℝ → ℝ} (hs : s < T) (hl : 0 < L) (hf : f (T,b) = 0)
    (hm : ∀ᶠ t in 𝓝[<] T, |f (t,b)| ≤ L*(T-t))
    (hx : ∀ t ∈ Ioo s T, ∀ x ∈ Icc (b-r) (b+r), DifferentiableAt ℝ (F t) x)
    (hz : Tendsto (fun p : Point => deriv (F p.1) p.2)
      (𝓝[Ioo s T ×ˢ Icc (b-r) (b+r)] (T,b)) (𝓝 0))
    (ht : HasDerivWithinAt (fun t => F t b) d (Iic T) T) :
    HasDerivWithinAt (fun t => F t (inverse f b r (t,0))) d (Iic T) T := by
  have he := h.at_center T (right_mem_Icc.mpr hs.le) hf
  refine along_zero (A := fun t => inverse f b r (t,0)) hs h.radius
    (mul_pos (by norm_num : (0:ℝ)<2) hl) he ?_ hx hz ht
  filter_upwards [hm,Ioo_mem_nhdsLT hs] with t ht hst
  have hh := h.displacement (q := (t,0)) (Ioo_subset_Icc_self hst)
    (by simp; linarith [h.radius]) (show b ∈ Icc (b-r) (b+r) from
      ⟨sub_le_self _ h.radius.le,le_add_of_nonneg_right h.radius.le⟩)
  simp only [zero_sub,abs_neg] at hh
  linarith only [ht,hh]

/-- At a double zero, the time derivative of the spacing at fixed
pressure label equals the old derivative divided by the pressure slope.
No differentiable extension in time is required for this slope. -/
theorem speed {J : ℝ → ℝ → ℝ} (hs : s < T) (hl : 0 < L) (hf : f (T,b) = 0)
    (hm : ∀ᶠ t in 𝓝[<] T, |f (t,b)| ≤ L*(T-t))
    (hx : ∀ t ∈ Ioo s T, ∀ x ∈ Icc (b-r) (b+r), DifferentiableAt ℝ (J t) x)
    (hz : Tendsto (fun p : Point => deriv (J p.1) p.2)
      (𝓝[Ioo s T ×ˢ Icc (b-r) (b+r)] (T,b)) (𝓝 0))
    (hJ : J T b = 0)
    (ht : HasDerivWithinAt (fun t => J t b) d (Iic T) T)
    (hμ : Tendsto (fun t => deriv (fiber f t) (inverse f b r (t,0)))
      (𝓝[<] T) (𝓝 (deriv (fiber f T) b))) :
    HasDerivWithinAt (fun t => J t (inverse f b r (t,0)) /
      deriv (fiber f t) (inverse f b r (t,0))) (d/deriv (fiber f T) b) (Iic T) T := by
  have h₀ := h.at_center T (right_mem_Icc.mpr hs.le) hf
  have hd := h.follow hs hl hf hm hx hz ht
  have hn : 0 < deriv (fiber f T) b := lt_of_lt_of_le (by norm_num)
    (h.derivative _ (right_mem_Icc.mpr hs.le) _ ⟨sub_le_self _ h.radius.le,
      le_add_of_nonneg_right h.radius.le⟩)
  rw [hasDerivWithinAt_iff_tendsto_slope,
    show Iic T \ {T} = Iio T by ext x; simp [lt_iff_le_and_ne]] at hd ⊢
  apply (hd.div hμ hn.ne').congr'
  filter_upwards with t
  simp only [Pi.div_apply,slope_def_field,h₀,hJ,sub_zero,zero_div]
  ring

end Strip
end
end MHDFourCusp.MHD.Pressure
