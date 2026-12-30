import MHDFourCusp.PlaneGlobal

/-!
# Joint smoothness of a scalar flow with a parameter

The velocity F(ε,t,x) has compact support for the moment. We compare two
solutions with different ε but the same initial label. Averaging the two
partial derivatives of F along the segment joining their arguments gives
an exact inhomogeneous linear equation for their difference. Its integrating
factor first proves continuity in ε, then supplies the missing derivative.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneFlow.Parameter
open Set Filter MeasureTheory Topology
open scoped ContDiff NNReal
noncomputable section

abbrev Triple := ℝ × Point
abbrev ScalarFamily := Triple → ℝ
def slice (F : ScalarFamily) (e : ℝ) : Scalar := fun z => F (e,z)

structure Global (F : ScalarFamily) : Prop where
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F
  bound : ∀ q, |F q| ≤ 2

structure Flow (F X : ScalarFamily) : Prop where
  global : Global F
  section_flow : ∀ e, PlaneFlow.Flow (slice F e) (slice X e)

variable {F X H : ScalarFamily} {n : ℕ}

theorem Global.section_global (h : Global F) (e : ℝ) : PlaneFlow.Global (slice F e) := by
  refine ⟨h.smooth.comp (contDiff_const.prodMk contDiff_id),?_,fun _ => h.bound _⟩
  apply HasCompactSupport.of_support_subset_isCompact (h.compact.image continuous_snd)
  exact fun q hq => ⟨(e,q),subset_tsupport F hq,rfl⟩

theorem Global.flow (h : Global F) : ∃ X, Flow F X := by
  choose Y hy using fun e => (h.section_global e).flow
  exact ⟨Function.uncurry Y,h,hy⟩

def prim (H : ScalarFamily) (z : Triple) := ∫ t in (0:ℝ)..z.2.1, H (z.1,t,z.2.2)

theorem prim_eq (H : ScalarFamily) :
    prim H = fun z => z.2.1 * average (fun q : Triple × ℝ =>
      H (q.1.1, q.1.2.1*q.2, q.1.2.2)) z := by
  funext z
  simpa only [smul_eq_mul, mul_zero, mul_one, prim, average] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun s => H (z.1,s,z.2.2)) z.2.1).symm

theorem continuous_prim (h : Continuous H) : Continuous (prim H) := by
  rw [prim_eq]
  refine continuous_snd.fst.mul (continuous_average (h.comp ?_))
  fun_prop

theorem smooth_prim (h : ContDiff ℝ n H) : ContDiff ℝ n (prim H) := by
  rw [prim_eq]
  refine contDiff_snd.fst.mul (smooth_average (h.comp ?_))
  exact contDiff_fst.fst.prodMk ((contDiff_fst.snd.fst.mul contDiff_snd).prodMk contDiff_fst.snd.snd)

theorem derivative_prim (h : Continuous H) (e t a : ℝ) :
    HasDerivAt (fun s => prim H (e,s,a)) (H (e,t,a)) t := by
  have hc : Continuous (fun s => H (e,s,a)) :=
    h.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private def segment (p q : Triple) (s : ℝ) := q + s • (p-q)

/-- Secant coefficient in a fixed direction, evaluated also on the diagonal. -/
def slope (F : ScalarFamily) (u p q : Triple) :=
  ∫ s in (0:ℝ)..1, fderiv ℝ F (segment p q s) u

@[simp] theorem slope_self (F : ScalarFamily) (u p : Triple) :
    slope F u p p = fderiv ℝ F p u := by simp [slope,segment]

theorem Global.smooth_slope (h : Global F) (u : Triple) :
    ContDiff ℝ ∞ (fun z : Triple × Triple => slope F u z.1 z.2) := by
  apply contDiff_infty.mpr
  intro m
  have hf := (contDiff_infty.mp (h.smooth.fderiv_right (m := ∞) (by simp)) m)
  let g := fun z : (Triple × Triple) × ℝ => segment z.1.1 z.1.2 z.2
  have hg : ContDiff ℝ m g := contDiff_fst.snd.add
    (contDiff_snd.smul (contDiff_fst.fst.sub contDiff_fst.snd))
  exact smooth_average ((hf.comp hg).clm_apply contDiff_const)

def E : Triple := (1,0,0)
def Z : Triple := (0,0,1)

theorem Global.increment (h : Global F) (e d t x y : ℝ) :
    F (e,t,x) - F (d,t,y) =
      (x-y)*slope F Z (e,t,x) (d,t,y) + (e-d)*slope F E (e,t,x) (d,t,y) := by
  let p : Triple := (e,t,x)
  let q : Triple := (d,t,y)
  have hseg (s : ℝ) : HasDerivAt (segment p q) (p-q) s := by
    simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (p-q)).const_add q
  have hc := (h.smooth.continuous_fderiv (by simp)).comp
    (continuous_iff_continuousAt.mpr fun s => (hseg s).continuousAt)
  have hi (v : Triple) : Continuous (fun s => fderiv ℝ F (segment p q s) v) :=
    hc.clm_apply continuous_const
  have hd (s : ℝ) : HasDerivAt (F ∘ segment p q)
      ((x-y)*fderiv ℝ F (segment p q s) Z + (e-d)*fderiv ℝ F (segment p q s) E) s := by
    have h₁ := ((h.smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt s (hseg s)
    have he : p-q = (x-y) • Z + (e-d) • E := by ext <;> simp [p,q,Z,E]
    rw [he,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h₁
    exact h₁
  have h₁ := ((continuous_const (y := x-y)).mul (hi Z)).intervalIntegrable (μ := volume) 0 1
  have h₂ := ((continuous_const (y := e-d)).mul (hi E)).intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  simpa [slope,segment,p,q] using he.symm

theorem Global.slope_bound (h : Global F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u, ‖u‖ = 1 → ∀ p q, ‖slope F u p q‖ ≤ C := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)
  refine ⟨L,L.coe_nonneg,?_⟩
  intro u hu p q
  have b (z : Triple) : ‖fderiv ℝ F z u‖ ≤ (L : ℝ) := by
    have d := ((h.smooth.differentiable (by simp)) z).hasFDerivAt.le_of_lipschitz hL
    exact ((fderiv ℝ F z).le_opNorm u).trans (by rw [hu,mul_one]; exact d)
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := (L : ℝ))
    (f := fun s => fderiv ℝ F (segment p q s) u) (a := 0) (b := 1)
    (fun _ _ => b _)).trans (by simp)

/-- The straight segment connects arguments at the same time, same label
and different parameters. -/
def along (X : ScalarFamily) (z : Triple) : Triple := (z.1,z.2.1,X z)

def sec (F X : ScalarFamily) (d : ℝ) (v : Triple) (z : Triple) :=
  slope F v (along X z) (along X (d,z.2))

def variation (F X : ScalarFamily) (d : ℝ) (z : Triple) :=
  Real.exp (prim (sec F X d Z) z) *
    prim (fun p => sec F X d E p * Real.exp (-prim (sec F X d Z) p)) z

namespace Flow
variable (h : Flow F X)
include h

theorem origin (e a : ℝ) : X (e,0,a) = a := (h.section_flow e).origin a

theorem ode (e t a : ℝ) :
    HasDerivAt (fun s => X (e,s,a)) (F (e,t,X (e,t,a))) t :=
  (h.section_flow e).ode t a

theorem sec_cont (d e a : ℝ) (v : Triple) :
    Continuous (fun t => sec F X d v (e,t,a)) := by
  have h₁ (b : ℝ) : Continuous (fun t => along X (b,t,a)) :=
    continuous_const.prodMk (continuous_id.prodMk (continuous_iff_continuousAt.mpr
      fun t => (h.ode b t a).continuousAt))
  exact (h.global.smooth_slope v).continuous.comp ((h₁ e).prodMk (h₁ d))

/-- The difference quotient is computed without dividing by ε−d. -/
theorem difference (d e t a : ℝ) :
    X (e,t,a) - X (d,t,a) = (e-d)*variation F X d (e,t,a) := by
  let α := fun s => sec F X d Z (e,s,a)
  let β := fun s => sec F X d E (e,s,a)
  let W := fun s => prim (sec F X d Z) (e,s,a)
  let H := fun s => (X (e,s,a)-X (d,s,a)) * Real.exp (-W s)
  have ha : Continuous α := h.sec_cont d e a Z
  have hw (s : ℝ) : HasDerivAt W (α s) s :=
    intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 s)
      (ha.stronglyMeasurableAtFilter _ _) ha.continuousAt
  have hd (s : ℝ) : HasDerivAt H ((e-d) * (β s * Real.exp (-W s))) s := by
    have hd₁ := ((h.ode e s a).sub (h.ode d s a)).mul (hw s).neg.exp
    rw [h.global.increment] at hd₁
    convert hd₁ using 1
    unfold α β sec along
    ring
  have hc : Continuous (fun s => (e-d) * (β s * Real.exp (-W s))) :=
    continuous_const.mul ((h.sec_cont d e a E).mul
      (continuous_iff_continuousAt.mpr fun s => (hw s).neg.exp.continuousAt))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_const_mul] at he
  simp only [H,h.origin,sub_self,zero_mul,zero_div,sub_zero,Real.exp_neg,← div_eq_mul_inv] at he
  have he' := (div_eq_iff (Real.exp_pos _).ne').mp he.symm
  unfold variation
  rw [he']
  change ((e-d) * ∫ s in (0:ℝ)..t, β s / Real.exp (W s)) * Real.exp (W t) =
    (e-d) * (Real.exp (W t) * ∫ s in (0:ℝ)..t, β s * Real.exp (-W s))
  simp only [Real.exp_neg,← div_eq_mul_inv]
  ring

omit h in
private theorem prim_bound {C : ℝ} (hC : ∀ v, ‖v‖ = 1 → ∀ p q,
    ‖slope F v p q‖ ≤ C) (d e t a : ℝ) :
    |prim (sec F X d Z) (e,t,a)| ≤ C*|t| := by
  have hz : ‖Z‖ = 1 := by simp [Z,Prod.norm_def]
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (fun _ _ => hC Z hz _ _)).trans
  simp

/-- The bound is uniform in both parameters and the label. -/
theorem variation_bound : ∃ B : ℝ → ℝ, Continuous B ∧ ∀ d e t a, |variation F X d (e,t,a)| ≤ B t := by
  obtain ⟨C,hc,hC⟩ := h.global.slope_bound
  refine ⟨fun t => Real.exp (C*|t|)*(C*Real.exp (C*|t|)*|t|),by fun_prop,?_⟩
  intro d e t a
  have hb := prim_bound (X := X) hC d e t a
  have hg : ‖E‖ = 1 := by simp [E,Prod.norm_def]
  have hi (s : ℝ) (hs : s ∈ uIoc 0 t) : |s| ≤ |t| := by
    have hs' := uIoc_subset_uIcc hs
    rcases mem_uIcc.mp hs' with h₁|h₁
    · rw [abs_of_nonneg h₁.1,abs_of_nonneg (h₁.1.trans h₁.2)]
      exact h₁.2
    · rw [abs_of_nonpos h₁.2,abs_of_nonpos (h₁.1.trans h₁.2)]
      exact neg_le_neg h₁.1
  rw [variation, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans hb)) ?_
    (abs_nonneg _) (Real.exp_pos _).le
  rw [← Real.norm_eq_abs]
  unfold prim
  change ‖∫ s in (0:ℝ)..t, sec F X d E (e,s,a) * Real.exp (-prim (sec F X d Z) (e,s,a))‖ ≤ _
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C*Real.exp (C*|t|)) ?_).trans
    (by simp)
  intro s hs
  rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul (hC E hg _ _) _ (Real.exp_pos _).le hc
  rw [Real.exp_le_exp]
  exact (neg_le_abs _).trans ((prim_bound (X := X) hC d e s a).trans
    (mul_le_mul_of_nonneg_left (hi s hs) hc))

theorem continuous : Continuous X := by
  obtain ⟨B,hb,hB⟩ := h.variation_bound
  apply continuous_iff_continuousAt.mpr
  intro z
  have hc : Continuous (fun p : Triple => |p.1-z.1| * B p.2.1) := by fun_prop
  have hz : Tendsto (fun p : Triple => |p.1-z.1| * B p.2.1) (𝓝 z) (𝓝 0) := by
    simpa using hc.tendsto z
  have hl : Tendsto (fun p : Triple => X p - X (z.1,p.2)) (𝓝 z) (𝓝 0) := by
    apply squeeze_zero_norm _ hz
    rintro ⟨e,t,a⟩
    rw [h.difference, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hB _ _ _ _) (abs_nonneg _)
  have ht : Tendsto (fun p : Triple => X (z.1,p.2)) (𝓝 z) (𝓝 (X z)) :=
    (h.section_flow z.1).continuous.continuousAt.tendsto.comp (continuous_snd.tendsto z)
  simpa [ContinuousAt] using hl.add ht

theorem continuous_variation (d : ℝ) : Continuous (variation F X d) := by
  have ha : Continuous (along X) := continuous_fst.prodMk (continuous_snd.fst.prodMk h.continuous)
  have hs (v : Triple) : Continuous (sec F X d v) :=
    (h.global.smooth_slope v).continuous.comp
      (ha.prodMk (ha.comp (continuous_const.prodMk continuous_snd)))
  have hc := continuous_prim (hs Z)
  exact hc.rexp.mul (continuous_prim ((hs E).mul hc.neg.rexp))

omit h in
private theorem product_derivative {M : ScalarFamily} (hM : Continuous M) (z : Triple) :
    HasFDerivAt (fun w : Triple => (w.1-z.1)*M w)
      (M z • ContinuousLinearMap.fst ℝ ℝ Point) z := by
  rw [HasFDerivAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(hM.tendsto z).eventually (Metric.ball_mem_nhds _ hc)] with w hw
  rw [dist_eq_norm] at hw
  change ‖(w.1-z.1)*M w - (z.1-z.1)*M z - M z*(w.1-z.1)‖ ≤ _
  rw [show (w.1-z.1)*M w - (z.1-z.1)*M z - M z*(w.1-z.1) =
        (M w-M z)*(w.1-z.1) by ring, norm_mul, Prod.norm_def]
  exact mul_le_mul hw.le (le_max_left ..) (norm_nonneg _) hc.le

/-- Evaluation on the diagonal gives the two derivatives of the velocity
on the actual trajectory. -/
def coefficient (F X : ScalarFamily) (v : Triple) (z : Triple) :=
  fderiv ℝ F (along X z) v

def stretch (F X : ScalarFamily) (z : Triple) :=
  Real.exp (prim (coefficient F X Z) z)

def response (F X : ScalarFamily) (z : Triple) :=
  stretch F X z * prim (fun w =>
    coefficient F X E w * Real.exp (-prim (coefficient F X Z) w)) z

omit h in
theorem sec_diagonal (z : Triple) (v : Triple) :
    sec F X z.1 v z = coefficient F X v z := by
  unfold sec coefficient
  exact slope_self F _ _

omit h in
theorem diagonal (z : Triple) : variation F X z.1 z = response F X z := by
  simp only [variation,response,stretch,prim,sec,along,slope_self,coefficient]

theorem stretch_eq (z : Triple) :
    jac (slice F z.1) (slice X z.1) z.2 = stretch F X z := by
  have he (e : ℝ) (p : Point) :
      dx (slice F e) p = fderiv ℝ F (e,p) Z := by
    have hd : HasFDerivAt (fun q : Point => (e,q))
        ((0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Point)) p :=
      (hasFDerivAt_const e p).prodMk (hasFDerivAt_id p)
    have h₁ : HasFDerivAt (slice F e)
        ((fderiv ℝ F (e,p)).comp ((0 : Point →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Point))) p :=
      ((h.global.smooth.differentiable (by simp)) _).hasFDerivAt.comp p hd
    rw [dx,h₁.fderiv]
    rfl
  simp only [jac,primitive,he,stretch,prim,coefficient,along,slice]

def total (F X : ScalarFamily) (z : Triple) :=
  (F (along X z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    stretch F X z • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.snd ℝ ℝ Point) +
    response F X z • ContinuousLinearMap.fst ℝ ℝ Point

theorem derivative (z : Triple) : HasFDerivAt X (total F X z) z := by
  have ds := ((h.section_flow z.1).derivative z.2).comp z (hasFDerivAt_snd (𝕜 := ℝ))
  have de := product_derivative (h.continuous_variation z.1) z
  rw [diagonal] at de
  rw [h.stretch_eq z] at ds
  apply (ds.add de).congr_of_eventuallyEq
  exact Eventually.of_forall fun w => sub_eq_iff_eq_add'.mp (h.difference z.1 w.1 w.2.1 w.2.2)

/-- The induction is in the joint differentiability index. The primitive
includes the varying time endpoint via the fixed-interval formula. -/
theorem smooth : ContDiff ℝ ∞ X := by
  apply contDiff_infty.mpr
  intro m
  induction m with
  | zero => simpa [contDiff_zero] using h.continuous
  | succ m ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (h.derivative z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ X = total F X from funext fun z => (h.derivative z).fderiv]
    have ha : ContDiff ℝ m (along X) :=
      contDiff_fst.prodMk (contDiff_snd.fst.prodMk ih)
    have hb (u : Triple) : ContDiff ℝ m (coefficient F X u) :=
      ((contDiff_infty.mp (h.global.smooth.fderiv_right (m := ∞)
        (by simp)) m).comp ha).clm_apply contDiff_const
    have h₁ := smooth_prim (hb Z)
    have h₂ := h₁.exp
    have h₃ : ContDiff ℝ m (response F X) :=
      h₂.mul (smooth_prim ((hb E).mul h₁.neg.exp))
    have h₄ := (contDiff_infty.mp h.global.smooth m).comp ha
    exact (((h₄.smul contDiff_const).add (h₂.smul contDiff_const)).clm_comp contDiff_const).add
      (h₃.smul contDiff_const)

end Flow
end
end MHDFourCusp.PlaneFlow.Parameter
