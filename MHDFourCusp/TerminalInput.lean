import MHDFourCusp.LastGraph
import MHDFourCusp.TerminalBounds
import MHDFourCusp.LabelRegular
import MHDFourCusp.EndpointOrder

/-!
# Recovering the entire input to the physical endpoint theorem

The outer label interval is fixed before the solution is constructed.
The inner interval is used to pass to the time trace. All the bounds on
that interval follow from the estimates on the regular side.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD MHD.Linearized PlaneRays PlaneFlow Set Filter Topology Family

variable {R S T : ℝ → ℝ} {K : Set State} {U : PlaneRays.Profile} {i : Family}
  {ε η w D C m r u : ℝ}

theorem first_label_bound (i : Family) : |firstLabel i| ≤ 1 := by
  unfold firstLabel
  rw [abs_mul,abs_of_pos Bump.q_pos]
  have hi : |i.sign| = 1 := by rcases i.sign_cases with h|h <;> simp [h]
  rw [hi,one_mul]
  exact Bump.q_lt_one.le

theorem strip_sub (hr : r ≤ 1) :
    (timingData i).strip η r ε (finalTime i ε η u) ⊆ box i ε η u := by
  intro q hq
  have ha := abs_le.mp (first_label_bound i)
  have hb : firstLabel i-r ≤ q.2 ∧ q.2 ≤ firstLabel i+r := hq.2
  exact ⟨hq.1,by constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]⟩

theorem delay_large (η w : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ R, EarlierGraph ε η w R →
      0 < w → ∀ i, 73 ≤ (timingData i).time ε - η := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), 73*ε < rightFast.τ/2 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
      (by simpa using half_pos rightFast.τ_pos)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds h,self_mem_nhdsWithin]
    with ε he hp R hg hw i
  have ht := (hg.1.bounds ((timingData i).position ε)).1
  rw [hg.1.plateau i _ (by rw [sub_self,abs_zero]; exact (div_pos hw hp).le)] at ht
  exact ((lt_div_iff₀ hp).mpr he).le.trans ht

def Accuracy (ε D : ℝ) : Prop :=
  ∀ T U, Regular T U ε → (∀ x, T x ≤ horizon/ε) →
    ∀ z, Below T z → 73 ≤ z.1 → ∀ i, |α U i z| ≤ 18 →
    ∀ y ∈ Icc 73 z.1, LabelPropagation.Values i U (X U i) (y,α U i z) ε D

theorem accuracy : ∃ D > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), Accuracy ε D :=
  LabelPropagation.on_regular (δ := 1/2) horizon_pos.le (by norm_num) le_rfl
    (by norm_num [Entry.radius]) (by norm_num) (by norm_num)

theorem RaisedRays.attained (h : RaisedRays ε η w 18 i R u T U) {q : Point}
    (hq : q ∈ box i ε η u) : Attained T U i q.1 q.2 :=
  (h.core hq.1 (abs_le.mpr hq.2)).1

theorem Control.terminal (c : Control ε K C) (g : RaisedGraph ε η w i R S)
    (hm : 0 < m) (low : Shield ε m R) (hu : 0 < u) (f : Front ε (stage R S) u)
    (h : RaisedRays ε η w 18 i R u (stage R S u) U) (acc : Accuracy ε D)
    (ht : 73 ≤ (timingData i).time ε - η) (hr : r ≤ 1) :
    PlaneEndpoint.Regular i 1 D η r ε (finalTime i ε η u) K
      (Icc (-18) 18) (box i ε η u) U (X U i) := by
  have htop (x) := (h.roof.lt_horizon x).le
  have e := c.estimate _ _ h.regular htop
  have time (q) (hq : q ∈ box i ε η u) : 73 ≤ q.1 := ht.trans hq.1.1
  have values (q) (hq : q ∈ box i ε η u) : LabelPropagation.Values i U (X U i) q ε D := by
    have a := h.attained hq
    have hv := acc _ _ h.regular htop _ a.below (time q hq) i
    rw [a.inverse] at hv
    exact hv (abs_le.mpr hq.2) q.1 ⟨time q hq,le_rfl⟩
  let A := (timingData i).strip η r ε (finalTime i ε η u)
  have sub : A ⊆ box i ε η u := strip_sub hr
  have cv : Convex ℝ A := (convex_Ico _ _).prod (convex_Icc _ _)
  have b : TerminalBounds i U (X U i) A :=
    TerminalBounds.of_estimates e (by decide) cv
      (fun _ hq => (h.attained (sub hq)).below)
      (fun _ hq => (h.attained (sub hq)).inverse)
      (fun q hq => time q (sub hq)) (fun _ hq => abs_le.mpr (sub hq).2)
  refine ⟨?_,?_,fun _ hq => hq.1,fun _ hq => hq.2,sub,
    fun _ hq => h.regular.physical _ (h.attained hq).below,
    fun _ hq => (h.attained hq).characteristic,?_,
    fun q hq => (values q hq).expansion.position,
    fun q hq => (values q hq).expansion.J,
    fun _ => c.continuation g hm low hu f h,
    fun q hq => (values q (sub hq)).first,fun q hq => (values q (sub hq)).second,
    fun q hq => (values q (sub hq)).rate,fun q hq => (values q (sub hq)).wave,
    b.Jbound,b.firstBound,b.secondBound,b.Xbound,b.vbound,c.compact.isClosed,c.oblique,
    fun _ hq => e.bg.states _ (h.attained (sub hq)).below,b.state_uniform,b.weak_uniform⟩
  · exact lt_add_of_pos_right _ (mul_pos (mul_pos two_pos g.delay) hu)
  · unfold finalTime
    linarith only [mul_le_mul_of_nonneg_left f.member.2 g.delay.le]
  · intro q hq
    have j := e.bg.jacobian i (h.attained hq).below
    rw [(h.attained hq).inverse] at j
    exact (Real.exp_pos _).trans_eq j.symm

end MHDFourCusp.Regional
end
