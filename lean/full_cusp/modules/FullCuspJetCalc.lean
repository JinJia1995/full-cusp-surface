import FullCuspProduce
import FullCuspPeriodic

/-!
# Coordinate derivative bounds under a scalar clock change

The map sends x to x + r(x) eₜ. A derivative in direction i thus
gives one native derivative in direction i and a time derivative
multiplied by ∂ᵢr. We iterate this rule with a bound on *all* shorter
words, so the product rule does not require a separate enumeration
of the terms at each order.
-/

namespace Cusp.FullClock.JetCalc
open Cartesian Set Chain Filter
open scoped Topology ContDiff
noncomputable section

open FullMixed FullCurrent

/-- The empty word is included. -/
structure Control (n : ℕ) (K : ℝ) (f : Coord → ℝ) (x : Coord) : Prop where
  smooth : ContDiffAt ℝ n f x
  bound : ∀ w : List (Index 2), w.length ≤ n → |mixed dir w f x| ≤ K

variable {n : ℕ} {K M : ℝ} {f g r : Coord → ℝ} {x : Coord}

namespace Control

theorem zero (h : Control n K f x) : |f x| ≤ K := h.bound [] (Nat.zero_le _)

theorem nonneg (h : Control n K f x) : 0 ≤ K := (abs_nonneg _).trans h.zero

theorem shrink (h : Control (n+1) K f x) : Control n K f x :=
  ⟨h.smooth.of_le (Nat.cast_le.mpr (Nat.le_succ _)),
    fun w hw => h.bound w (hw.trans (Nat.le_succ _))⟩

theorem diff (h : Control (n+1) K f x) (j : Index 2) :
    Control n K (directional dir j f) x :=
  ⟨(h.smooth.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const,
    fun w hw => h.bound (j::w) (Nat.succ_le_succ hw)⟩

theorem congr (h : Control n K f x) (eq : g =ᶠ[𝓝 x] f) : Control n K g x :=
  ⟨h.smooth.congr_of_eventuallyEq eq, fun w hw => by
    rw [(Germ.mixed_eventuallyEq dir w eq).eq_of_nhds]
    exact h.bound w hw⟩

theorem compact_zero (h : ContDiffAt ℝ 0 f x) (b : |f x| ≤ K) : Control 0 K f x := by
  refine ⟨by simpa only [Nat.cast_zero] using h, ?_⟩
  intro w hw
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)]
  exact b

theorem assemble (smooth : ContDiffAt ℝ (↑(n+1 : ℕ)) f x) (b : |f x| ≤ K)
    (derivative : ∀ j, Control n K (directional dir j f) x) : Control (n+1) K f x := by
  refine ⟨smooth, ?_⟩
  rintro (_|⟨j,w⟩) hw
  · exact b
  · exact (derivative j).bound w (Nat.le_of_succ_le_succ hw)

theorem add (h : Control n K f x) (k : Control n M g x) :
    Control n (K+M) (fun z => f z + g z) x := by
  have base := (abs_add_le _ _).trans (add_le_add h.zero k.zero)
  induction n generalizing f g with
  | zero => exact compact_zero (by simpa using h.smooth.add k.smooth) base
  | succ n ih =>
    apply assemble (h.smooth.add k.smooth) base
    intro j
    apply (ih (h.diff j) (k.diff j) ((abs_add_le _ _).trans
      (add_le_add (h.diff j).zero (k.diff j).zero))).congr
    filter_upwards [h.smooth.eventually (by simp), k.smooth.eventually (by simp)] with z hf hg
    unfold directional
    rw [fderiv_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
    rfl

theorem mul (h : Control n K f x) (k : Control n M g x) :
    Control n (2^n*K*M) (fun z => f z * g z) x := by
  induction n generalizing f g with
  | zero =>
    apply compact_zero (by simpa using h.smooth.mul k.smooth)
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul h.zero k.zero (abs_nonneg _) h.nonneg
  | succ n ih =>
    apply assemble (h.smooth.mul k.smooth)
    · rw [abs_mul]
      have le := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n+1)
      exact mul_le_mul (h.zero.trans (le_mul_of_one_le_left h.nonneg le)) k.zero
        (abs_nonneg _) (mul_nonneg (by positivity) h.nonneg)
    intro j
    have bound := (ih h.shrink (k.diff j)).add (ih (h.diff j) k.shrink)
    rw [show (2:ℝ)^(n+1)*K*M = 2^n*K*M + 2^n*K*M by ring]
    apply bound.congr
    filter_upwards [h.smooth.eventually (by simp), k.smooth.eventually (by simp)] with z hf hg
    unfold directional
    rw [fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
    rw [mul_comm (g z)]

end Control

/-- Displacement measured in time units, at fixed y and label. -/
def shift (r : Coord → ℝ) (x : Coord) : Coord := x + r x • dir none

theorem shift_smooth (h : ContDiffAt ℝ n r x) : ContDiffAt ℝ n (shift r) x :=
  contDiffAt_id.add (h.smul contDiffAt_const)

theorem shift_derivative (h : DifferentiableAt ℝ r x) (k : DifferentiableAt ℝ f (shift r x))
    (i : Index 2) :
    directional dir i (f ∘ shift r) x =
      directional dir i f (shift r x) + directional dir i r x *
        directional dir none f (shift r x) := by
  have dh := (hasFDerivAt_id (𝕜 := ℝ) x).add (h.hasFDerivAt.smul_const (dir none))
  unfold directional
  rw [(k.hasFDerivAt.comp x dh).fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
    smul_eq_mul]

def budget (K M : ℝ) : ℕ → ℝ
  | 0 => K
  | n+1 => budget K M n + 2^n * M * budget K M n

theorem budget_ge (hk : 0 ≤ K) (hm : 0 ≤ M) (n : ℕ) : K ≤ budget K M n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [budget]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) (hk.trans ih)))

theorem Control.compose (h : Control n K f (shift r x)) (k : Control n M r x) :
    Control n (budget K M n) (f ∘ shift r) x := by
  induction n generalizing f with
  | zero => exact compact_zero (by simpa using h.smooth.comp x (shift_smooth k.smooth)) h.zero
  | succ n ih =>
    apply Control.assemble (h.smooth.comp x (shift_smooth k.smooth))
      (h.zero.trans (budget_ge h.nonneg k.nonneg _))
    intro j
    have bound := (ih (h.diff j) k.shrink).add ((k.diff j).mul (ih (h.diff none) k.shrink))
    rw [budget]
    apply bound.congr
    have near := (shift_smooth k.smooth).continuousAt.eventually (h.smooth.eventually (by simp))
    filter_upwards [near,k.smooth.eventually (by simp)] with z hf hr
    exact shift_derivative (hr.differentiableAt (by simp)) (hf.differentiableAt (by simp)) j

section Compact

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {e : Index 2 → Z} {F : Z → ℝ} {u : Z}

theorem smooth_word (e : Index 2 → Z) (w : List (Index 2))
    (hf : ContDiffAt ℝ n F u) (h : w.length ≤ n) :
    ContDiffAt ℝ (↑(n-w.length : ℕ)) (mixed e w F) u := by
  induction w generalizing F n with
  | nil => simpa only [List.length_nil, Nat.sub_zero] using hf
  | cons i w ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have dh : ContDiffAt ℝ n (directional e i F) u :=
        (hf.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const
      rw [mixed_cons,List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact ih dh (Nat.le_of_succ_le_succ h)

theorem uniform_words (e : Index 2 → Z) (F : Z → ℝ) {S : Set Z}
    (compact : IsCompact S) (smooth : ∀ x ∈ S, ContDiffAt ℝ n F x) :
    ∃ M : ℝ, 0 < M ∧ ∀ x ∈ S, ∀ w : List (Index 2), w.length ≤ n →
      |mixed e w F x| ≤ M := by
  let W := StripNorm.words (Index 2) n
  have cont (w : W) : ContinuousOn (mixed e w.val F) S :=
    fun x hx => (smooth_word e w.val (smooth x hx)
      (StripNorm.mem_words.mp w.property)).continuousAt.continuousWithinAt
  choose M hM using fun w : W => compact.exists_bound_of_continuousOn (cont w)
  obtain ⟨L,hL⟩ := (finite_range M).exists_le
  refine ⟨max L 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x hx w hw
  let i : W := ⟨w,StripNorm.mem_words.mpr hw⟩
  rw [← Real.norm_eq_abs]
  exact (hM i x hx).trans ((hL _ (mem_range_self i)).trans (le_max_left _ _))

theorem affine_words (L : Coord →L[ℝ] Z) (v : Z) (w : List (Index 2))
    (hf : ContDiffAt ℝ n F (L x + v)) (hw : w.length ≤ n) :
    mixed dir w (fun p => F (L p + v)) x =
      mixed (L ∘ dir) w F (L x + v) := by
  induction w generalizing F n with
  | nil => rfl
  | cons i w ih =>
    cases n with
    | zero => simp at hw
    | succ n =>
      have diff : ContDiffAt ℝ n (directional (L ∘ dir) i F) (L x + v) :=
        (hf.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const
      rw [mixed_cons,mixed_cons,← ih diff (Nat.le_of_succ_le_succ hw)]
      apply (Germ.mixed_eventuallyEq dir w _).eq_of_nhds
      filter_upwards [((L.continuous.add continuous_const).tendsto x).eventually
        (hf.eventually (by simp))] with p hp
      exact DFunLike.congr_fun
        (((hp.differentiableAt (by simp)).hasFDerivAt.comp p
          (L.hasFDerivAt.add_const v)).fderiv) (dir i)

end Compact

/-- The point in the amplitude chart corresponding to the new physical
time. Its transverse coordinate and amplitude remain unchanged. -/
def tilted (d : Plane → ℝ) (x : Coord) : Coord := (x.1 / (1+d x.2.1),x.2)

def delay (d : Plane → ℝ) (x : Coord) : ℝ := x.1 / (1+d x.2.1) - x.1

theorem tilted_shift (d : Plane → ℝ) : tilted d = shift (delay d) := by
  funext x
  apply Prod.ext <;> simp [tilted,shift,delay,dir]

def delayFamily (p : Param × Coord) := delay (modes p.1) p.2

def parameterSlice := ContinuousLinearMap.inr ℝ Param Coord

def box (B R : ℝ) : Set (Param × Coord) :=
  Metric.closedBall 0 (1/6) ×ˢ (Icc (-B) B ×ˢ ({0} ×ˢ Icc (-R) R))

theorem compact_box (B R : ℝ) : IsCompact (box B R) :=
  (isCompact_closedBall 0 (1/6)).prod
    (isCompact_Icc.prod (isCompact_singleton.prod isCompact_Icc))

theorem denominator (a : Param) (ha : ‖a‖ ≤ 1/6) : 0 < 1 + modes a 0 := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at ha
  have h (i) : |a.2.1 i| ≤ 1/6 := (norm_le_pi_norm a.2.1 i).trans ha.2.1
  have h₀ : |a.1| ≤ 1/6 := ha.1
  simp [modes]
  linarith [(abs_le.mp h₀).1,(abs_le.mp (h 0)).1,(abs_le.mp (h 1)).1]

theorem delay_at_box (n : ℕ) {B R : ℝ} {p : Param × Coord} (h : p ∈ box B R) :
    ContDiffAt ℝ n delayFamily p := by
  have hc : ContDiff ℝ n (fun q : Param × Coord => modes q.1 q.2.2.1) :=
    (show ContDiff ℝ n (fun q : Param × Plane => modes q.1 q.2) from by
      exact contDiff_infty.mp modes_smooth n).comp
      (contDiff_fst.prodMk (by fun_prop : ContDiff ℝ n (fun q : Param × Coord => q.2.2.1)))
  have denom : 1 + modes p.1 p.2.2.1 ≠ 0 := by
    rw [show p.2.2.1 = 0 from h.2.2.1]
    exact (denominator p.1 (by simpa [Metric.mem_closedBall] using h.1)).ne'
  have t : ContDiffAt ℝ n (fun q : Param × Coord => q.2.1) p :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  exact (t.div (contDiffAt_const.add hc.contDiffAt) denom).sub t

/-- Recenter the trigonometric coefficients at the angle under study.
The recentered coefficient still lies in a fixed compact ball. -/
theorem recenter {δ : ℝ} (i : Parameter δ) (y : Plane) (p : Coord) :
    delay i.d p =
      delayFamily (parameterSlice p + (coeff i.κ i.p (i.z-y),0,-y,0)) := by
  change p.1 / (1+i.d p.2.1) - p.1 =
    (p.1+0) / (1 + modes ((0:Param) + coeff i.κ i.p (i.z-y)) (p.2.1 + -y)) - (p.1+0)
  rw [zero_add,i.rate,coeff_eq,add_zero,show p.2.1 + -y - (i.z-y) = p.2.1 - i.z by abel]

theorem uniform_delay_order (n : ℕ) (B R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ}, δ ≤ 1/12 → ∀ i : Parameter δ, ∀ (t : ℝ) (y : Plane) (a : ℝ),
      t ∈ Icc (-B) B → a ∈ Icc (-R) R → Control n M (delay i.d) (t,y,a) := by
  obtain ⟨M,hM,bound⟩ := uniform_words (n := n) (parameterSlice ∘ dir) delayFamily
    (compact_box B R) (fun _ h => delay_at_box n h)
  refine ⟨M,hM,?_⟩
  intro δ hδ i t y a ht ha
  let v : Param × Coord := (coeff i.κ i.p (i.z-y),0,-y,0)
  let x := (t,y,a)
  have inside : parameterSlice x + v ∈ box B R := by
    have hc : ‖coeff i.κ i.p (i.z-y)‖ ≤ 1/6 := by
      linarith [coeff_norm i.slope (i.z-y),i.radius]
    change ((0 : Param)+coeff i.κ i.p (i.z-y),t+0,y + -y,a+0) ∈ box B R
    simp only [zero_add,add_zero,add_neg_cancel]
    exact ⟨by simpa [Metric.mem_closedBall] using hc,ht,rfl,ha⟩
  have smooth : ContDiffAt ℝ n delayFamily (parameterSlice x + v) := by
    exact delay_at_box n inside
  rw [show delay i.d = fun p => delayFamily (parameterSlice p + v) from funext (recenter i y)]
  refine ⟨smooth.comp x (parameterSlice.contDiff.contDiffAt.add contDiffAt_const),?_⟩
  intro w hw
  rw [affine_words parameterSlice v w smooth hw]
  exact bound _ inside w hw

theorem uniform_delay (B R : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {δ : ℝ}, δ ≤ 1/12 → ∀ i : Parameter δ, ∀ (t : ℝ) (y : Plane) (a : ℝ),
      t ∈ Icc (-B) B → a ∈ Icc (-R) R → Control 3 M (delay i.d) (t,y,a) := uniform_delay_order 3 B R

end
end Cusp.FullClock.JetCalc
#print axioms Cusp.FullClock.JetCalc.Control.compose
#print axioms Cusp.FullClock.JetCalc.uniform_delay
