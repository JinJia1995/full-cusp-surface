import MHDFourCusp.CuspTube
import MHDFourCusp.PlaneReference

/-!
# Two-sided bounds for the spacing in pressure coordinates

At fixed time compare an arbitrary pressure label with the image of
the original singular ray. The pressure label and the original label
are uniformly equivalent. We make this comparison before minimizing
the pressure spacing.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

def lo (i : Family) := min ((timingData i).k/2) ((timingData i).curvature/4)
def hi (i : Family) := max (3*(timingData i).k/2) (3*(timingData i).curvature/4)
def lower (i : Family) := lo i / 8
def upper (i : Family) := 8 * hi i

theorem lo_pos (i : Family) : 0 < lo i :=
  lt_min (half_pos (timingData i).k_pos) (div_pos (timingData i).curvature_pos (by norm_num))

theorem hi_pos (i : Family) : 0 < hi i :=
  lt_of_lt_of_le (div_pos (mul_pos (by norm_num) (timingData i).k_pos) two_pos) (le_max_left _ _)

theorem lower_pos (i : Family) : 0 < lower i := div_pos (lo_pos i) (by norm_num)
theorem upper_pos (i : Family) : 0 < upper i := mul_pos (by norm_num) (hi_pos i)

variable {ε η D r R ρ l t b d s y x₀ : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point}

theorem Chart.spacing_trace (ch : Chart i U l t b) {J : FirstContact.Scalar}
    (hc : ContinuousOn (fun s => J s y) (Icc l t))
    (hp : ∀ s < t, J s = PlaneEndpoint.J (X U i) s)
    (hy : y ∈ inner b) (hs : s ∈ Ioc l t) : ch.position 1 0 (s,y) = J s y := by
  rcases hs.2.eq_or_lt with rfl | ht
  · have hj := (hc _ (right_mem_Icc.mpr ch.start.le)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Ioo_mem_nhdsLT ch.start) Ioo_subset_Icc_self)
    refine tendsto_nhds_unique_of_eventuallyEq (ch.trajectory.limit ch.start hy 1 0) hj.tendsto ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (congrFun (hp u hu) y).symm
  · rw [hp s ht]
    exact ch.trajectory.eq 1 0 (show (s,y) ∈ past l t b from ⟨⟨hs.1,ht⟩,hy⟩)

theorem initial_shape (h : Ready ε η D r C T U τ a x)
    (ch : Chart i U ((timingData i).time ε-η) (τ i) (a i))
    (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i))
    (hy : y ∈ inner (a i)) (hy' : y ∈ Icc (firstLabel i-r) (firstLabel i+r)) :
    lo i * (ε*(τ i-s)+(y-a i)^2) ≤ ch.position 1 0 (s,y) ∧
    ch.position 1 0 (s,y) ≤ hi i * (ε*(τ i-s)+(y-a i)^2) := by
  obtain ⟨J,Y,v,G,A,b,u,w,hp,_,reg,hc,_⟩ := h.formation.formation i
  have ha : a i ∈ Icc (firstLabel i-r) (firstLabel i+r) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,hit,_⟩ := (h.formation.hit i).trace
    exact Ioo_subset_Icc_self hit.interior
  have he := ch.spacing_trace (reg.base.vertical ha) hp.spacing (middle (a i))
    (right_mem_Ioc.mpr ch.start)
  have hab : a i = b := hc.unique _ ha (he.symm.trans (contact h i ch).zero)
  subst b
  rw [ch.spacing_trace (reg.base.vertical hy') hp.spacing hy hs]
  exact hc.quadratic reg h.formation.endpoints.separation.positive (Ioc_subset_Icc_self hs) hy'

theorem Window.distances (w : Window i U l t b x₀ d R)
    (hq : q ∈ outgoing (Ioc l t) R) :
    |w.A q - b| ≤ 2 * |q.2-w.ray q.1| ∧ |q.2-w.ray q.1| ≤ 2 * |w.A q - b| := by
  have hb : b ∈ Icc (b-R) (b+R) :=
    ⟨sub_le_self _ w.size.1.le,le_add_of_nonneg_right w.size.1.le⟩
  refine ⟨w.strip.displacement hq.1 (abs_lt.mpr hq.2).le hb,?_⟩
  let f := fiber (w.ch.pressure d) q.1
  have hf : ∀ z ∈ Icc (b-R) (b+R), HasDerivAt f (deriv f z) z :=
    fun _ hz => w.strip.deriv_at hq.1 hz
  have hd (z) (hz : z ∈ Icc (b-R) (b+R)) : ‖deriv f z‖ ≤ (2:ℝ) := by
    rw [Real.norm_eq_abs,abs_le]
    have he : |deriv f z - 1| < 1/2 := w.slope _ hq.1 _ hz
    rw [abs_lt] at he
    constructor <;> linarith
  have hh := (convex_Icc (𝕜 := ℝ) _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (hf z hz).differentiableAt) hd hb
    (show w.A q ∈ Icc (b-R) (b+R) from Ioo_subset_Icc_self (w.strip.maps hq).2)
  have he : f (w.A q) = q.2 := (w.strip.spec hq.1 (abs_lt.mpr hq.2).le).2.1
  rw [he,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  exact hh

theorem scale_shape {A Y j μ h : ℝ} (i : Family)
    (ht : 0 ≤ h) (ha : |A| ≤ 2*|Y|) (hy : |Y| ≤ 2*|A|)
    (hm : 1/2 < μ ∧ μ < 3/2) (hj : lo i*(h+A^2) ≤ j ∧ j ≤ hi i*(h+A^2)) :
    lower i*(h+Y^2) ≤ j/μ ∧ j/μ ≤ upper i*(h+Y^2) := by
  have hs {a b : ℝ} (h : |a| ≤ 2*|b|) : a^2 ≤ 4*b^2 := by
    have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [mul_pow,sq_abs,sq_abs] at he
    norm_num at he
    exact he
  have hp : 0 < μ := lt_trans (by norm_num) hm.1
  constructor
  · rw [le_div_iff₀ hp]
    apply le_trans (mul_le_mul_of_nonneg_left (show μ ≤ 2 by linarith [hm.2])
      (mul_nonneg (lower_pos i).le (add_nonneg ht (sq_nonneg _))))
    unfold lower
    apply le_trans _ hj.1
    linarith only [mul_le_mul_of_nonneg_left (hs hy) (lo_pos i).le,mul_nonneg (lo_pos i).le ht]
  · rw [div_le_iff₀ hp]
    apply le_trans _ (mul_le_mul_of_nonneg_left hm.1.le
      (mul_nonneg (upper_pos i).le (add_nonneg ht (sq_nonneg _))))
    unfold upper
    apply le_trans hj.2
    linarith only [mul_le_mul_of_nonneg_left (hs ha) (hi_pos i).le,mul_nonneg (hi_pos i).le ht]

theorem window_shape (h : Ready ε η D r C T U τ a x) (w : Reference ε η R U τ a x i)
    (hρ : 0 < ρ) (hR : ρ < R/4) (hr : 3*ρ + PlaneEndpoint.budget C * ε ≤ r)
    (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (hu : |w.ray s| ≤ ρ/4) :
    Tube.Slice (fiber w.J s) ρ (lower i) (upper i) (ε*(τ i-s)) (w.ray s) := by
  have mem {y} (hy : y ∈ Tube.Labels ρ) : (s,y) ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R :=
    ⟨hs,abs_lt.mp ((abs_le.mpr hy).trans_lt hR)⟩
  have ht := mul_nonneg h.formation.endpoints.separation.positive.le (sub_nonneg.mpr hs.2)
  refine ⟨hρ,lower_pos _,upper_pos _,ht,hu,?_,?_⟩
  · exact w.smooth_J.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => mem hy)
  intro y hy
  have hq := mem hy
  have hd := w.distances hq
  have hA : |w.A (s,y)-a i| ≤ 3*ρ := by
    have h₁ : |y-w.ray s| ≤ |y|+|w.ray s| := abs_sub _ _
    have hd' : |w.A (s,y)-a i| ≤ 2*|y-w.ray s| := hd.1
    linarith only [hρ,h₁,hu,abs_le.mpr hy,hd']
  have ha : w.A (s,y) ∈ Icc (firstLabel i-r) (firstLabel i+r) := by
    have he := abs_le.mp (h.formation.endpoints.close i).label
    rw [abs_le] at hA
    constructor <;> linarith only [he.1,he.2,hr,hA.1,hA.2]
  exact scale_shape i ht hd.1 hd.2 (w.μ_bounds hq)
    (initial_shape h w.ch hs (w.maps hq).2 ha)

end MHDFourCusp.Terminal
end
