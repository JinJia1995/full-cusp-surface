import MHDFourCusp.PressureStrip
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The pressure inverse up to the terminal time

The scalar root is already uniquely defined at the top by monotonicity.
Its displacement estimate gives continuity in the relative topology.
We invert the triangular differential of (t,a) ↦ (t,f(t,a)) directly in
that topology. Its second row is smooth in the original differential
whenever the label derivative is nonzero. Induction then gives every
finite order, without extending the original field beyond the top.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.Pressure
open PlaneEquations Set Filter
open scoped Topology ContDiff
noncomputable section

abbrev incoming (I : Set ℝ) (b r : ℝ) := I ×ˢ Ioo (b-r) (b+r)
abbrev outgoing (I : Set ℝ) (r : ℝ) := I ×ˢ Ioo (-(r/4)) (r/4)

variable {f : Scalar} {I : Set ℝ} {b r t a α s T R : ℝ} {q : Point}

theorem fiber_differential (hf : DifferentiableOn ℝ f (incoming I b r))
    (ht : t ∈ I) (ha : a ∈ Ioo (b-r) (b+r)) :
    deriv (fiber f t) a = fderivWithin ℝ f (incoming I b r) (t,a) (0,1) := by
  have hd : HasDerivAt (fun y => (t,y)) (0,1) a :=
    (hasDerivAt_const a t).prodMk (hasDerivAt_id' a)
  have hh := (hf (t,a) ⟨ht,ha⟩).hasFDerivWithinAt.comp_hasDerivWithinAt a
    (hd.hasDerivWithinAt (s := Ioo (b-r) (b+r))) (fun _ hy => ⟨ht,hy⟩)
  exact (hh.hasDerivAt (isOpen_Ioo.mem_nhds ha)).deriv

/-- The second row of the inverse triangular matrix. -/
def inverseRow (D : Point →L[ℝ] ℝ) : Point →L[ℝ] ℝ :=
  (D (0,1))⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - D (1,0) • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem inverseRow_apply (D : Point →L[ℝ] ℝ) (v : Point) :
    inverseRow D v = (v.2 - D (1,0)*v.1) / D (0,1) := by
  rw [div_eq_inv_mul]
  rfl

private theorem split_row (D : Point →L[ℝ] ℝ) (q : Point) :
    D q = D (1,0)*q.1 + D (0,1)*q.2 := by
  calc
    _ = D (q.1 • ((1,0) : Point) + q.2 • ((0,1) : Point)) := by
      congr 1
      ext <;> simp
    _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring

private def triangular (D : Point →L[ℝ] ℝ) (h : D (0,1) ≠ 0) : Point ≃L[ℝ] Point :=
  ContinuousLinearEquiv.equivOfInverse ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod D)
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (inverseRow D))
    (by
      intro p
      refine Prod.ext rfl ?_
      change inverseRow D (p.1,D p) = p.2
      rw [inverseRow_apply]
      simp only [split_row D p,add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ h)
    (by
      intro p
      refine Prod.ext rfl ?_
      change D (p.1,inverseRow D p) = p.2
      rw [split_row D (p.1,inverseRow D p)]
      simp only [inverseRow_apply,mul_div_cancel₀ _ h]
      ring)

namespace Strip

variable (h : Strip f I b r)
include h

theorem maps : MapsTo (vertical (inverse f b r)) (outgoing I r) (incoming I b r) :=
  fun _ hq => ⟨hq.1,(h.spec hq.1 (abs_lt.mpr hq.2).le).1⟩

theorem rightInverse (hq : q ∈ outgoing I r) :
    vertical f (vertical (inverse f b r) q) = q :=
  Prod.ext rfl (h.spec hq.1 (abs_lt.mpr hq.2).le).2.1

/-- Only continuity at interior labels is needed here. -/
theorem continuousOn (hf : ContinuousOn f (incoming I b r)) :
    ContinuousOn (inverse f b r) (outgoing I r) := by
  intro q hq
  let a := inverse f b r q
  have ha : a ∈ Ioo (b-r) (b+r) := (h.maps hq).2
  have he : f (q.1,a) = q.2 := (h.spec hq.1 (abs_lt.mpr hq.2).le).2.1
  have hc : ContinuousWithinAt (fun y : Point => (y.1,a)) (outgoing I r) q :=
    (continuous_fst.prodMk continuous_const).continuousWithinAt
  have hl := (hf (q.1,a) ⟨hq.1,ha⟩).tendsto.comp
    (hc.tendsto_nhdsWithin (t := incoming I b r) (fun _ hy => ⟨hy.1,ha⟩))
  have hh : Tendsto Prod.snd (𝓝[outgoing I r] q) (𝓝 q.2) :=
    continuous_snd.continuousWithinAt
  have hv := (hh.sub hl).abs.const_mul 2
  simp only [he,sub_self,abs_zero,mul_zero] at hv
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq]
  exact h.displacement hy.1 (abs_lt.mpr hy.2).le (Ioo_subset_Icc_self ha)

theorem nonzero (hf : DifferentiableOn ℝ f (incoming I b r)) (hq : q ∈ outgoing I r) :
    fderivWithin ℝ f (incoming I b r) (vertical (inverse f b r) q) (0,1) ≠ 0 := by
  have hi := h.maps hq
  rw [vertical,← fiber_differential (a := inverse f b r q) hf hq.1 hi.2]
  exact ((show (0:ℝ) < 1/2 by norm_num).trans_le
    (h.derivative _ hq.1 _ (Ioo_subset_Icc_self hi.2))).ne'

theorem gradient (hf : DifferentiableOn ℝ f (incoming I b r)) (hq : q ∈ outgoing I r) :
    HasFDerivWithinAt (inverse f b r)
      (inverseRow (fderivWithin ℝ f (incoming I b r) (vertical (inverse f b r) q)))
      (outgoing I r) q := by
  let e := triangular _ (h.nonzero hf hq)
  have hc : ContinuousWithinAt (vertical (inverse f b r)) (outgoing I r) q :=
    continuous_fst.continuousWithinAt.prodMk (h.continuousOn hf.continuousOn q hq)
  have hd : HasFDerivWithinAt (vertical f) (e : Point →L[ℝ] Point)
      (incoming I b r) (vertical (inverse f b r) q) :=
    hasFDerivAt_fst.hasFDerivWithinAt.prodMk (hf _ (h.maps hq)).hasFDerivWithinAt
  exact (HasFDerivWithinAt.of_local_left_inverse (hc.tendsto_nhdsWithin h.maps)
    hd hq (eventually_of_mem self_mem_nhdsWithin fun _ hy => h.rightInverse hy)).snd

/-- Smoothness on any time interval of unique differentiation, closed
endpoints included. -/
theorem smoothOn (hI : UniqueDiffOn ℝ I) (hf : ContDiffOn ℝ ∞ f (incoming I b r)) :
    ContDiffOn ℝ ∞ (inverse f b r) (outgoing I r) := by
  have hd := hf.differentiableOn (by simp)
  have hu : UniqueDiffOn ℝ (outgoing I r) := hI.prod isOpen_Ioo.uniqueDiffOn
  have hv : UniqueDiffOn ℝ (incoming I b r) := hI.prod isOpen_Ioo.uniqueDiffOn
  have hD : ContDiffOn ℝ ∞ (fderivWithin ℝ f (incoming I b r)) (incoming I b r) :=
    hf.fderivWithin hv (by simp)
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact h.continuousOn hf.continuousOn
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    refine ⟨fun hn => False.elim (by simp at hn),_,?_,fun q hq => h.gradient hd hq⟩
    have hc := (contDiffOn_infty.mp hD n).comp (contDiffOn_fst.prodMk ih) h.maps
    exact ((hc.clm_apply contDiffOn_const).inv (fun _ hq => h.nonzero hd hq)).smul
      (contDiffOn_const.sub ((hc.clm_apply contDiffOn_const).smul contDiffOn_const))

theorem differential (hI : UniqueDiffOn ℝ I) (hf : DifferentiableOn ℝ f (incoming I b r))
    (hq : q ∈ outgoing I r) (v : Point) :
    fderivWithin ℝ (inverse f b r) (outgoing I r) q v =
      (v.2 - fderivWithin ℝ f (incoming I b r) (vertical (inverse f b r) q) (1,0)*v.1) /
      deriv (fiber f q.1) (inverse f b r q) := by
  rw [(h.gradient hf hq).fderivWithin ((hI.prod isOpen_Ioo.uniqueDiffOn) q hq),
    inverseRow_apply,fiber_differential (a := inverse f b r q) hf hq.1 (h.maps hq).2]
  rfl

theorem differential_time (hI : UniqueDiffOn ℝ I)
    (hf : DifferentiableOn ℝ f (incoming I b r)) (hq : q ∈ outgoing I r) :
    fderivWithin ℝ (inverse f b r) (outgoing I r) q (1,0) =
      -fderivWithin ℝ f (incoming I b r) (vertical (inverse f b r) q) (1,0) /
        deriv (fiber f q.1) (inverse f b r q) := by
  rw [h.differential hI hf hq]
  simp

theorem differential_label (hI : UniqueDiffOn ℝ I)
    (hf : DifferentiableOn ℝ f (incoming I b r)) (hq : q ∈ outgoing I r) :
    fderivWithin ℝ (inverse f b r) (outgoing I r) q (0,1) =
      (deriv (fiber f q.1) (inverse f b r q))⁻¹ := by
  rw [h.differential hI hf hq]
  simp

theorem time_deriv (hf : DifferentiableOn ℝ f (incoming I b r))
    (ht : t ∈ I) (ha : |α| < r/4) :
    HasDerivWithinAt (fun u => inverse f b r (u,α))
      (-fderivWithin ℝ f (incoming I b r) (t,inverse f b r (t,α)) (1,0) /
       deriv (fiber f t) (inverse f b r (t,α))) I t := by
  have hq : (t,α) ∈ outgoing I r := ⟨ht,abs_lt.mp ha⟩
  have dx : HasDerivAt (fun u => (u,α)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t α)
  have d := (h.gradient hf hq).comp_hasDerivWithinAt t (t := outgoing I r)
    (dx.hasDerivWithinAt (s := I)) (fun _ hu => ⟨hu,hq.2⟩)
  rw [fiber_differential (a := inverse f b r (t,α)) hf ht (h.maps hq).2]
  simpa only [inverseRow_apply,vertical,mul_one,zero_sub,Function.comp_def] using d

end Strip

/-- The half-open strip in the incoming chart is sufficient. -/
theorem Strip.smooth_closed (h : Strip f (Ioc s T) b r)
    (hf : ContDiffOn ℝ ∞ f (Ioc s T ×ˢ Ioo (b-r) (b+r))) :
    ContDiffOn ℝ ∞ (inverse f b r) (Ioc s T ×ˢ Ioo (-(r/4)) (r/4)) :=
  h.smoothOn (uniqueDiffOn_Ioc _ _) hf

theorem Strip.terminal_time (h : Strip f (Ioc s T) b r)
    (hf : ContDiffOn ℝ ∞ f (incoming (Ioc s T) b r)) (hs : s < T) (ha : |α| < r/4) :
    HasDerivWithinAt (fun u => inverse f b r (u,α))
      (-fderivWithin ℝ f (incoming (Ioc s T) b r) (T,inverse f b r (T,α)) (1,0) /
       deriv (fiber f T) (inverse f b r (T,α))) (Iic T) T :=
  (h.time_deriv (hf.differentiableOn (by simp)) (right_mem_Ioc.mpr hs) ha).mono_of_mem_nhdsWithin
    (Ioc_mem_nhdsLE hs)

/-- In the normalized coordinates the pressure derivative in the label
direction equals one at the terminal center. First fix a label radius
using continuity of that derivative, then shorten the time interval
until the drift at the central label is at most r/8. -/
theorem local_strip (hs : s < T) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Ioc s T ×ˢ Ioo (b-R) (b+R)))
    (h₀ : f (T,b) = 0) (h₁ : deriv (fiber f T) b = 1) :
    ∃ l ∈ Ioo s T, ∃ r ∈ Ioo (0:ℝ) R, Strip f (Ioc l T) b r := by
  let S := incoming (Ioc s T) b R
  have hm : (T,b) ∈ S := ⟨right_mem_Ioc.mpr hs,sub_lt_self _ hR,lt_add_of_pos_right _ hR⟩
  have hu : UniqueDiffOn ℝ S := (uniqueDiffOn_Ioc s T).prod isOpen_Ioo.uniqueDiffOn
  let d := fun q => fderivWithin ℝ f S q (0,1)
  have hd : ContinuousOn d S :=
    ((hf.fderivWithin hu (m := ∞) (by simp)).clm_apply contDiffOn_const).continuousOn
  have hdiff := hf.differentiableOn (by simp)
  have e : d (T,b) = 1 := (fiber_differential hdiff hm.1 hm.2).symm.trans h₁
  obtain ⟨δ,hδ,hder⟩ := Metric.continuousWithinAt_iff.mp (hd _ hm) (1/2) (by norm_num)
  let r := min R δ / 2
  have hr := half_pos (lt_min hR hδ)
  have hsmall := half_lt_self (lt_min hR hδ)
  have hrR : r < R := hsmall.trans_le (min_le_left _ _)
  have hrδ : r < δ := hsmall.trans_le (min_le_right _ _)
  obtain ⟨u,hu',hval⟩ := Metric.continuousWithinAt_iff.mp (hf.continuousOn _ hm)
    (r/8) (div_pos hr (by norm_num))
  let l := max ((s+T)/2) (T-min δ u)
  have hl : s < l := lt_of_lt_of_le (by linarith : s < (s+T)/2) (le_max_left _ _)
  have hlT : l < T := max_lt (by linarith) (sub_lt_self _ (lt_min hδ hu'))
  have tm {t : ℝ} (ht : t ∈ Ioc l T) : t ∈ Ioc s T ∧ dist t T < min δ u := by
    refine ⟨⟨hl.trans ht.1,ht.2⟩,?_⟩
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ht.2)]
    linarith only [ht.1,show T - min δ u ≤ l from le_max_right _ _]
  refine ⟨l,⟨hl,hlT⟩,r,⟨hr,hrR⟩,hr,?_,?_⟩
  · intro t ht
    obtain ⟨ht',ht''⟩ := tm ht
    have h := hval (x := (t,b)) ⟨ht',hm.2⟩ (by
      rw [Prod.dist_eq]
      exact max_lt (ht''.trans_le (min_le_right _ _)) (by simpa using hu'))
    rw [h₀,Real.dist_eq,sub_zero] at h
    exact h.le
  · intro t ht a ha
    obtain ⟨ht',ht''⟩ := tm ht
    have ha' : a ∈ Ioo (b-R) (b+R) := ⟨by linarith only [ha.1,hrR],by linarith only [ha.2,hrR]⟩
    have h := hder (x := (t,a)) ⟨ht',ha'⟩ (by
      rw [Prod.dist_eq]
      apply max_lt (ht''.trans_le (min_le_left _ _))
      change dist a b < δ
      rw [Real.dist_eq,abs_lt]
      exact ⟨by linarith only [ha.1,hrδ],by linarith only [ha.2,hrδ]⟩)
    rw [e,Real.dist_eq,abs_lt] at h
    rw [fiber_differential hdiff ht' ha']
    change 1/2 ≤ d (t,a)
    linarith only [h.1]

/-- Local existence and the normalized first derivatives in one statement. -/
theorem closed_inverse (hs : s < T) (hR : 0 < R)
    (hf : ContDiffOn ℝ ∞ f (Ioc s T ×ˢ Ioo (b-R) (b+R)))
    (h₀ : f (T,b) = 0) (h₁ : deriv (fiber f T) b = 1) :
    ∃ l ∈ Ioo s T, ∃ r ∈ Ioo (0:ℝ) R, Strip f (Ioc l T) b r ∧
      ContDiffOn ℝ ∞ (inverse f b r) (outgoing (Ioc l T) r) ∧
      inverse f b r (T,0) = b ∧
      HasDerivAt (fiber (inverse f b r) T) 1 0 ∧
      HasDerivWithinAt (fun u => inverse f b r (u,0))
        (-fderivWithin ℝ f (incoming (Ioc s T) b R) (T,b) (1,0)) (Iic T) T := by
  obtain ⟨l,hl,r,hr,h⟩ := local_strip hs hR hf h₀ h₁
  have sub : incoming (Ioc l T) b r ⊆ incoming (Ioc s T) b R :=
    fun _ hq => ⟨⟨hl.1.trans hq.1.1,hq.1.2⟩,by linarith only [hr.2,hq.2.1],
      by linarith only [hr.2,hq.2.2]⟩
  have ht : T ∈ Ioc l T := right_mem_Ioc.mpr hl.2
  have hz : |(0:ℝ)| < r/4 := by rw [abs_zero]; linarith only [hr.1]
  have he := h.at_center T ht h₀
  have hv : (T,b) ∈ incoming (Ioc l T) b r :=
    ⟨ht,sub_lt_self _ hr.1,lt_add_of_pos_right _ hr.1⟩
  have hu : UniqueDiffOn ℝ (incoming (Ioc l T) b r) :=
    (uniqueDiffOn_Ioc _ _).prod isOpen_Ioo.uniqueDiffOn
  have d := (((hf.differentiableOn (by simp) _ (sub hv)).hasFDerivWithinAt).mono sub).fderivWithin
    (hu _ hv)
  refine ⟨l,hl,r,hr,h,h.smooth_closed (hf.mono sub),he,?_,?_⟩
  · simpa only [he,h₁,inv_one] using h.inverse_deriv ht hz
  · simpa only [he,h₁,d,div_one] using h.terminal_time (hf.mono sub) hl.2 hz

/-- A field already smooth up to the incoming face remains so after
changing to pressure labels. -/
theorem Strip.relabel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Point → E}
    (h : Strip f (Ioc s T) b r) (hf : ContDiffOn ℝ ∞ f (incoming (Ioc s T) b r))
    (hU : ContDiffOn ℝ ∞ U (incoming (Ioc s T) b r)) :
    ContDiffOn ℝ ∞ (U ∘ vertical (inverse f b r)) (outgoing (Ioc s T) r) :=
  hU.comp (contDiffOn_fst.prodMk (h.smooth_closed hf)) h.maps

end
end MHDFourCusp.MHD.Pressure
