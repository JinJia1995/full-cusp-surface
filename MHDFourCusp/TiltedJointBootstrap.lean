import MHDFourCusp.TiltedJointClock
import Continuation
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Closing the temporary spacing-rate and energy bounds together

The time derivative of the spacing and the energy are tested against
one barrier. Only the evaluations at individual labels need a right
derivative. The labels attaining the largest drift need not coincide
with those attaining the least spacing.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set
open Closing (combinedRate)

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  {J D : ℝ → X → ℝ} {m F W : ℝ → ℝ} {a b t ε K R B L Λ U : ℝ} {i : Family}

/-- The half-power drift spends two inverse amplitudes: one in
conversion of the norm and one from the clock. -/
theorem rate_drift (hc : Time.Clock m a t (clockFactor i*ε)) (he : 0 < ε)
    (hR : 0 ≤ R) (hU : 0 ≤ U) (hstart : m a ≤ R*ε^50)
    {d : ℝ → ℝ} (cd : ContinuousOn d (Icc a t))
    (hd : ∀ s ∈ Ico a t, ∃ w, HasDerivWithinAt d w (Ici s) s ∧
      |w| ≤ U/ε * m s ^ (-(1:ℝ)/2)) :
    |d t - d a| ≤ (2*U/clockFactor i)*Real.sqrt R*ε^23 := by
  have hk := clockFactor_pos i
  have h := Continuation.half_increment hc (div_nonneg hU he.le) cd hd
  refine h.trans ?_
  have hs : Real.sqrt (m a) - Real.sqrt (m t) ≤ Real.sqrt R * ε^25 := by
    refine (sub_le_self _ (Real.sqrt_nonneg _)).trans ((Real.sqrt_le_sqrt hstart).trans_eq ?_)
    rw [Real.sqrt_mul hR,show ε^50 = (ε^25)^2 by ring,Real.sqrt_sq (pow_nonneg he.le _)]
  exact (mul_le_mul_of_nonneg_left hs (by positivity :
    0 ≤ 2*(U/ε)/(clockFactor i*ε))).trans_eq (by field_simp; ring)

/-- Both radii are chosen after the integrable coefficients and the
collar budget, for all four families and independently of the prefix. -/
theorem four_reserves (R U L B : Family → ℝ) (hB : ∀ i, 0 < B i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ε, 0 < ε → ε ≤ δ → ∀ i : Family,
      (2*U i/clockFactor i)*Real.sqrt (R i)*ε^23 ≤ ε^5/2 ∧
      L i*(R i/clockFactor i)*ε^45 ≤ B i/2 := by
  apply four_radii
  intro i
  let f := fun ε : ℝ => (2*U i/clockFactor i)*Real.sqrt (R i)*ε^18
  let g := fun ε : ℝ => L i*(R i/clockFactor i)*ε^45
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have h₀ : (0:ℝ) ∈ {x | f x < 1/2} ∩ {x | g x < B i/2} := by
    have hb := hB i
    constructor <;> simp [f,g,hb]
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp
    ((isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const)) 0 h₀
  refine ⟨δ/2,by positivity,?_⟩
  intro ε he hε
  obtain ⟨h₁,h₂⟩ := h (show ε ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos he]
    linarith only [hδ,hε])
  change f ε < 1/2 at h₁
  change g ε < B i/2 at h₂
  refine ⟨?_,h₂.le⟩
  have hu := mul_le_mul_of_nonneg_right h₁.le (pow_nonneg he.le 5)
  unfold f at hu
  linarith only [hu]

/-- A joint continuation criterion on the given positive slab. Neither
the rate drift nor a bound on F is required on the entire interval. -/
theorem close_joint (h : Spacing.Slab J D m a b) (hab : a ≤ b)
    (he : 0 < ε) (hR : 0 ≤ R) (hB : 0 < B) (hU : 0 ≤ U)
    (hsmall : K*ε^2 + ε^5 ≤ (3/1000:ℝ)*i.k*ε)
    (hdsmall : (2*U/clockFactor i)*Real.sqrt R*ε^23 ≤ ε^5/2)
    (hface : L*(R/clockFactor i)*ε^45 ≤ B/2)
    (hinit : m a ≤ 1) (hstart : m a ≤ R*ε^50)
    (hpos : ∀ u ∈ Icc a b, ∀ z, 0 < J u z)
    (hentry : ∀ z, |D a z + ε*i.k| ≤ K*ε^2)
    (cf : ContinuousOn F (Icc a b)) (cw : ContinuousOn W (Icc a b))
    (hn : ∀ s ∈ Icc a b, 0 ≤ F s ∧ 0 ≤ W s) (hF : F a ≤ B)
    {G₉ G₄ G₁ : ℝ} (h₉ : 0 ≤ G₉) (h₄ : 0 ≤ G₄) (h₁ : 0 ≤ G₁)
    (hs : exponentBound (clockFactor i) R ε G₉ G₄ G₁ ≤ Real.log 2)
    (hΛ : 0 ≤ Λ) (hL : Λ*ε^4 ≤ L)
    (est : ∀ t ∈ Icc a b,
      (∀ s ∈ Icc a t, F s ≤ 4*B) →
      Time.Clock m a t (clockFactor i*ε) →
      (∀ s ∈ Ico a t, ∀ v, HasDerivWithinAt m v (Ici s) s →
        ∀ z, -D s z / J s z ≤ (101/100)*(-v/m s)) →
      ∀ s ∈ Ico a t,
        (∀ z, ∃ w, HasDerivWithinAt (fun u => D u z) w (Ici s) s ∧
          |w| ≤ U/ε * m s ^ (-(1:ℝ)/2)) ∧
        ∃ v, HasDerivWithinAt F v (Ici s) s ∧
          v + W s ≤ combinedRate G₉ G₄ G₁ (m s)*F s + Λ) :
    Time.Clock m a b (clockFactor i*ε) ∧
    (∀ s ∈ Ico a b, ∀ v, HasDerivWithinAt m v (Ici s) s →
      ∀ z, -D s z / J s z ≤ (101/100)*(-v/m s)) ∧
    ∀ t ∈ Icc a b, (∀ z, |D t z - D a z| ≤ ε^5/2) ∧
      F t + (∫ s in a..t, W s) ≤ 2*(F a + L*(R/clockFactor i)*ε^45) := by
  let d : C(ℝ × X, ℝ) := ⟨fun p => D p.1 p.2,h.speed⟩
  let g := fun s => max (F s - 4*B) (‖d.curry s - d.curry a‖ - ε^5)
  have cg : ContinuousOn g (Icc a b) :=
    (cf.sub continuousOn_const).sup
      ((d.curry.continuous.sub continuous_const).norm.sub continuous_const).continuousOn
  have ha := left_mem_Icc.mpr hab
  have he5 := pow_pos he 5
  have ga : g a < 0 := by
    simp only [g,sub_self,norm_zero,max_lt_iff]
    constructor <;> linarith only [hF,hB,he5]
  have improve (t) (ht : t ∈ Icc a b) (hg : ∀ s ∈ Icc a t, g s ≤ 0) :
      Time.Clock m a t (clockFactor i*ε) ∧
      (∀ s ∈ Ico a t, ∀ v, HasDerivWithinAt m v (Ici s) s →
        ∀ z, -D s z / J s z ≤ (101/100)*(-v/m s)) ∧
      ‖d.curry t - d.curry a‖ ≤ ε^5/2 ∧
      F t + (∫ s in a..t, W s) ≤ 2*(F a + L*(R/clockFactor i)*ε^45) := by
    have inc := Icc_subset_Icc_right (a := a) ht.2
    have hr : Spacing.Slab J D m a t :=
      ⟨h.joint,h.speed,fun s hs => h.deriv s ⟨hs.1,hs.2.trans_le ht.2⟩,
        fun s hs => h.least s (inc hs)⟩
    have hf (s) (hu : s ∈ Icc a t) : F s ≤ 4*B :=
      sub_nonpos.mp (max_le_iff.mp (hg s hu)).1
    have hd (s) (hu : s ∈ Ico a t) (z) : |D s z - D a z| ≤ ε^5 :=
      ((d.curry s - d.curry a).norm_coe_le_norm z).trans
        (sub_nonpos.mp (max_le_iff.mp (hg s (Ico_subset_Icc_self hu))).2)
    obtain ⟨hc,hsign⟩ := clock_from_entry hr ht.1 he hsmall hinit
      (fun s hu => hpos s (inc hu)) hentry hd
    have hh := est t ht hf hc hsign
    refine ⟨hc,hsign,?_,?_⟩
    · refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z => ?_
      have cd : Continuous (fun s => D s z) := h.speed.comp (continuous_id.prodMk continuous_const)
      exact (rate_drift hc he hR hU hstart cd.continuousOn (fun s hu => (hh s hu).1 z)).trans hdsmall
    · have ht' := right_mem_Icc.mpr ht.1
      have hbound := Closing.accumulate_combined hc h₉ h₄ h₁ hΛ (cf.mono inc) (cw.mono inc)
        (fun s hu => hn s (inc hu)) (fun s hu => (hh s hu).2) ht'
      have hmul := Real.exp_le_exp.mpr ((exponent_bound he (clockFactor_pos i) hR h₉ h₄ h₁
        (hc.pos a (left_mem_Icc.mpr ht.1)).le hstart).trans hs)
      rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at hmul
      exact hbound.trans (mul_le_mul hmul
        (add_le_add le_rfl (face_gain hc (clockFactor_pos i) he hstart ht' hΛ hL hR))
        (add_nonneg (hn a ha).1 (mul_nonneg hΛ (sub_nonneg.mpr ht.1))) (by norm_num))
  have strict := Continuation.first_contact cg ga (by
    intro t ht hg
    obtain ⟨_,_,hd,hf⟩ := improve t ht hg
    have hw : 0 ≤ ∫ s in a..t, W s :=
      intervalIntegral.integral_nonneg ht.1 fun s hu => (hn s (Icc_subset_Icc_right ht.2 hu)).2
    exact max_lt (by linarith only [hf,hw,hF,hface,hB]) (by linarith only [hd,he5]))
  have all (t) (ht : t ∈ Icc a b) := improve t ht fun s hu =>
    (strict s (Icc_subset_Icc_right ht.2 hu)).le
  obtain ⟨hc,hsign,_⟩ := all b (right_mem_Icc.mpr hab)
  refine ⟨hc,hsign,fun t ht => ⟨fun z => ?_,(all t ht).2.2.2⟩⟩
  exact ((d.curry t - d.curry a).norm_coe_le_norm z).trans (all t ht).2.2.1

end MHDFourCusp.MHD.PressureWord.Top.Joint
end
