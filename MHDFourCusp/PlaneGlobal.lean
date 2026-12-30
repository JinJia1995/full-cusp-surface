import MHDFourCusp.PlaneIntegral
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A scalar characteristic flow

The velocity in this file is smooth with compact support. We apply the result
to a cutoff of the physical velocity on a compact backward cone. No uniform
bound on derivatives is needed across cones approaching the singular graph.

An exact formula for the separation of two trajectories proves uniqueness
and gives the derivative of the flow in the initial label.
-/

set_option autoImplicit false

namespace MHDFourCusp.PlaneFlow
open MeasureTheory Filter Set Topology
open scoped ContDiff NNReal
noncomputable section

structure Global (F : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ F
  compact : HasCompactSupport F
  bound : ∀ z, |F z| ≤ 2

/-- A trajectory on a closed interval. The equation is required only inside. -/
structure Runs (F : Scalar) (Y : ℝ → ℝ) (r s : ℝ) : Prop where
  cont : ContinuousOn Y (Icc r s)
  ode : ∀ t ∈ Ioo r s, HasDerivAt Y (F (t,Y t)) t

def dx (F : Scalar) (z : Point) := fderiv ℝ F z (0,1)

def secant (F : Scalar) (p : ℝ × ℝ × ℝ) :=
  average (fun q : (ℝ × ℝ × ℝ) × ℝ =>
    dx F (q.1.1, q.1.2.2 + q.2 * (q.1.2.1 - q.1.2.2))) p

variable {F : Scalar} {Y Z : ℝ → ℝ} {r s : ℝ}

theorem Global.smooth_dx (h : Global F) : ContDiff ℝ ∞ (dx F) :=
  (h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Global.continuous_secant (h : Global F) : Continuous (secant F) := by
  let g := fun q : (ℝ × ℝ × ℝ) × ℝ =>
    (q.1.1, q.1.2.2 + q.2 * (q.1.2.1 - q.1.2.2))
  have hg : Continuous g := by unfold g; fun_prop
  exact continuous_average (h.smooth_dx.continuous.comp hg)

@[simp] theorem secant_same (F : Scalar) (t x : ℝ) :
    secant F (t,x,x) = dx F (t,x) := by
  simp [secant, average]

theorem Global.sub_eq (h : Global F) (t a b : ℝ) :
    F (t,a) - F (t,b) = (a-b) * secant F (t,a,b) := by
  let g := fun r : ℝ => (t, b + r * (a-b))
  have hg (r : ℝ) : HasDerivAt g (0, a-b) r := by
    simpa [g] using (hasDerivAt_const r t).prodMk
      (((hasDerivAt_id' r).mul_const (a-b)).const_add b)
  have hd (r : ℝ) : HasDerivAt (F ∘ g) ((a-b) * dx F (g r)) r := by
    have d := ((h.smooth.differentiable (by simp)) (g r)).hasFDerivAt.comp_hasDerivAt r (hg r)
    rw [show ((0,a-b) : Point) = (a-b) • ((0,1) : Point) by ext <;> simp,
      map_smul, smul_eq_mul] at d
    exact d
  have hc := continuous_const (y := a-b) |>.mul
    (h.smooth_dx.continuous.comp (continuous_iff_continuousAt.mpr
      (fun x => (hg x).continuousAt)))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ => hd r) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at eq
  simpa [g, secant, average] using eq.symm

theorem Runs.mono {u v : ℝ} (h : Runs F Y r s) (hu : r ≤ u) (hv : v ≤ s) :
    Runs F Y u v :=
  ⟨h.cont.mono (Icc_subset_Icc hu hv), fun t ht => h.ode t (Ioo_subset_Ioo hu hv ht)⟩

theorem Global.exists_runs (h : Global F) {t : ℝ} (ht : t ∈ Icc r s) (x : ℝ) :
    ∃ Y, Runs F Y r s ∧ Y t = x := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)
  have H : IsPicardLindelof (fun u y => F (u,y)) r t s x L (2*max (s-t) (t-r)) 2 := by
    refine ⟨ht, mul_nonneg (by norm_num) ((sub_nonneg.mpr ht.2).trans (le_max_left ..)),
      ?_, fun y _ => (h.smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn,
      fun u _ y _ => by simpa [Real.norm_eq_abs] using h.bound (u,y), le_rfl⟩
    intro u _
    apply LipschitzWith.lipschitzOnWith
    apply LipschitzWith.of_dist_le_mul
    intro a b
    simpa [Prod.dist_eq, max_eq_right dist_nonneg] using hL.dist_le_mul (u,a) (u,b)
  obtain ⟨Y,hx,hY⟩ := H.exists_forall_hasDerivWithinAt_Icc_eq x
  exact ⟨Y, ⟨fun u hu => (hY u hu).continuousWithinAt,
    fun u hu => (hY u (Ioo_subset_Icc_self hu)).hasDerivAt (Icc_mem_nhds hu.1 hu.2)⟩, hx⟩

theorem Global.difference (h : Global F) (hrs : r ≤ s)
    (hy : Runs F Y r s) (hz : Runs F Z r s) :
    Y s - Z s = (Y r - Z r) *
      Real.exp (∫ t in r..s, secant F (t,Y t,Z t)) := by
  rcases hrs.eq_or_lt with e|lt
  · subst s; simp
  let H := fun t => secant F (t,Y t,Z t)
  have hc : ContinuousOn H (Icc r s) :=
    h.continuous_secant.comp_continuousOn (continuousOn_id.prodMk (hy.cont.prodMk hz.cont))
  let J := fun t => H (projIcc r s hrs t)
  have hJ : Continuous J := hc.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) (fun t => (projIcc r s hrs t).2)
  have agree : EqOn J H (uIcc r s) := by
    rw [uIcc_of_le hrs]
    intro t ht
    simp [J,projIcc_of_mem hrs ht]
  let A := fun t => ∫ u in r..t, J u
  have dA (t : ℝ) : HasDerivAt A (J t) t :=
    intervalIntegral.integral_hasDerivAt_right (hJ.intervalIntegrable r t)
      (hJ.stronglyMeasurableAtFilter _ _) hJ.continuousAt
  let W := fun t => (Y t-Z t) * Real.exp (-A t)
  have cw : ContinuousOn W (Icc r s) := (hy.cont.sub hz.cont).mul
    (continuous_iff_continuousAt.mpr (fun t => (dA t).neg.exp.continuousAt)).continuousOn
  have dw (t : ℝ) (ht : t ∈ Ioo r s) : HasDerivAt W 0 t := by
    have e := ((hy.ode t ht).sub (hz.ode t ht)).mul (dA t).neg.exp
    rw [h.sub_eq, agree (show t ∈ uIcc r s by rw [uIcc_of_le hrs]; exact Ioo_subset_Icc_self ht)] at e
    convert e using 1
    unfold H
    ring
  obtain ⟨_,_,e⟩ := exists_hasDerivAt_eq_slope W (fun _ => 0) lt cw dw
  have eq : W s = W r := sub_eq_zero.mp
    ((div_eq_zero_iff.mp e.symm).resolve_right (sub_ne_zero.mpr lt.ne'))
  simp only [W,A,intervalIntegral.integral_same, neg_zero,Real.exp_zero,mul_one,
    Real.exp_neg, ← div_eq_mul_inv, div_one] at eq
  rw [← intervalIntegral.integral_congr (μ := volume) agree]
  exact (div_eq_iff (Real.exp_pos _).ne').mp eq

theorem Global.unique (h : Global F) (hy : Runs F Y r s) (hz : Runs F Z r s)
    {t : ℝ} (ht : t ∈ Icc r s) (e : Y t = Z t) :
    EqOn Y Z (Icc r s) := by
  intro u hu
  rcases le_total t u with l|l
  · have d := h.difference l (hy.mono ht.1 hu.2) (hz.mono ht.1 hu.2)
    exact sub_eq_zero.mp (by rw [d,e,sub_self,zero_mul])
  · have d := h.difference l (hy.mono hu.1 ht.2) (hz.mono hu.1 ht.2)
    rw [e, sub_self] at d
    exact sub_eq_zero.mp ((mul_eq_zero.mp d.symm).resolve_right (Real.exp_pos _).ne')

structure Flow (F X : Scalar) : Prop where
  global : Global F
  origin : ∀ a, X (0,a) = a
  ode : ∀ t a, HasDerivAt (fun u => X (u,a)) (F (t,X (t,a))) t

variable {X : Scalar}

theorem Flow.runs (h : Flow F X) (a r s : ℝ) :
    Runs F (fun u => X (u,a)) r s :=
  ⟨fun u _ => (h.ode u a).continuousAt.continuousWithinAt, fun u _ => h.ode u a⟩

theorem Global.flow (h : Global F) : ∃ X, Flow F X := by
  have ex (t a : ℝ) : ∃ Y, Runs F Y (min 0 t) (max 0 t) ∧ Y 0 = a :=
    h.exists_runs left_mem_uIcc a
  choose Y hY h0 using ex
  let X := fun z : Point => Y z.1 z.2 z.1
  refine ⟨X,h,fun a => h0 0 a,?_⟩
  intro t a
  let r := min 0 t - 1
  let s := max 0 t + 1
  have hr : (0 : ℝ) ∈ Icc r s :=
    ⟨by dsimp [r]; linarith [min_le_left (0:ℝ) t],
      by dsimp [s]; linarith [le_max_left (0:ℝ) t]⟩
  have ht : t ∈ Ioo r s :=
    ⟨by dsimp [r]; linarith [min_le_right (0:ℝ) t],
      by dsimp [s]; linarith [le_max_right (0:ℝ) t]⟩
  obtain ⟨Z,hz,e⟩ := h.exists_runs hr a
  have agree : (fun u => X (u,a)) =ᶠ[𝓝 t] Z := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    exact h.unique (hY u a) (hz.mono (le_min hr.1 hu.1) (max_le hr.2 hu.2)) left_mem_uIcc
      ((h0 u a).trans e.symm) right_mem_uIcc
  have d := (hz.ode t ht).congr_of_eventuallyEq agree
  rw [← agree.self_of_nhds] at d
  exact d

/-- The flow at each time parametrizes the entire real line. -/
theorem Flow.bijective (h : Flow F X) (t : ℝ) : Function.Bijective (fun a => X (t,a)) := by
  let r := min 0 t
  let s := max 0 t
  have h0 : (0 : ℝ) ∈ Icc r s := left_mem_uIcc
  have ht : t ∈ Icc r s := right_mem_uIcc
  constructor
  · intro a b e
    have eq := h.global.unique (h.runs a r s) (h.runs b r s) ht e h0
    simpa only [h.origin] using eq
  · intro x
    obtain ⟨Y,hy,e⟩ := h.global.exists_runs ht x
    exact ⟨Y 0,(h.global.unique (h.runs (Y 0) r s) hy h0 (h.origin _) ht).trans e⟩

def stretch (F X : Scalar) (b : ℝ) (z : Point) :=
  Real.exp (primitive (fun w => secant F (w.1,X w,X (w.1,b))) z)

theorem Flow.separation (h : Flow F X) (t a b : ℝ) :
    X (t,a) - X (t,b) = (a-b) * stretch F X b (t,a) := by
  unfold stretch primitive
  rcases le_total 0 t with ht|ht
  · simpa only [h.origin] using h.global.difference ht (h.runs a 0 t) (h.runs b 0 t)
  · have e := h.global.difference ht (h.runs a t 0) (h.runs b t 0)
    simp only [h.origin] at e
    rw [intervalIntegral.integral_symm, Real.exp_neg, ← div_eq_mul_inv]
    exact ((div_eq_iff (Real.exp_pos _).ne').mpr e).symm

theorem Global.secant_bound (h : Global F) :
    ∃ C : ℝ, ∀ p, ‖secant F p‖ ≤ C := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h.compact h.smooth (by simp)
  have b (z : Point) : ‖dx F z‖ ≤ L := by
    have d := ((h.smooth.differentiable (by simp)) z).hasFDerivAt.le_of_lipschitz hL
    have n : ‖((0,1) : Point)‖ = 1 := by simp [Prod.norm_def]
    exact ((fderiv ℝ F z).le_opNorm (0,1)).trans (by rw [n,mul_one]; exact d)
  refine ⟨L,fun p => ?_⟩
  unfold secant average
  apply le_trans (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (L : ℝ)) (fun t _ => b _))
  simp

theorem Flow.continuous (h : Flow F X) : Continuous X := by
  obtain ⟨C,hc⟩ := h.global.secant_bound
  apply continuous_iff_continuousAt.mpr
  intro z
  let B := fun w : Point => |w.2-z.2| * Real.exp (C * |w.1|)
  have hb : Continuous B := by unfold B; fun_prop
  have hb0 : Tendsto B (𝓝 z) (𝓝 0) := by
    simpa [B] using hb.tendsto z
  have hs : Tendsto (fun w : Point => X w - X (w.1,z.2)) (𝓝 z) (𝓝 0) := by
    apply squeeze_zero_norm _ hb0
    intro w
    change ‖X (w.1,w.2) - X (w.1,z.2)‖ ≤ _
    rw [h.separation,Real.norm_eq_abs,abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    unfold stretch primitive
    rw [abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
    apply le_trans (le_abs_self _)
    rw [← Real.norm_eq_abs]
    exact (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C) (fun t _ => hc _)).trans (by simp)
  have ht : Tendsto (fun w : Point => X (w.1,z.2)) (𝓝 z) (𝓝 (X z)) :=
    (h.ode z.1 z.2).continuousAt.tendsto.comp (continuous_fst.tendsto z)
  simpa [ContinuousAt] using hs.add ht

theorem Flow.continuous_stretch (h : Flow F X) (b : ℝ) : Continuous (stretch F X b) := by
  have hc : Continuous (fun w : Point => (w.1,X w,X (w.1,b))) :=
    continuous_fst.prodMk (h.continuous.prodMk
      (h.continuous.comp (continuous_fst.prodMk continuous_const)))
  exact (continuous_primitive (h.global.continuous_secant.comp hc)).rexp

private theorem derivative_product {M : Scalar} (hM : Continuous M) (z : Point) :
    HasFDerivAt (fun w : Point => (w.2-z.2)*M w)
      (M z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  rw [HasFDerivAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [(hM.tendsto z).eventually (Metric.ball_mem_nhds _ hc)] with w hw
  rw [dist_eq_norm] at hw
  change ‖(w.2-z.2)*M w - (z.2-z.2)*M z - M z*(w.2-z.2)‖ ≤ _
  rw [show (w.2-z.2)*M w - (z.2-z.2)*M z - M z*(w.2-z.2) =
        (M w-M z)*(w.2-z.2) by ring, norm_mul, Prod.norm_def]
  exact mul_le_mul hw.le (le_max_right ..) (norm_nonneg _) hc.le

/-- The Jacobian of the map sending an initial position to its position at time t. -/
def jac (F X : Scalar) (z : Point) :=
  Real.exp (primitive (fun w => dx F (w.1,X w)) z)

theorem Flow.derivative (h : Flow F X) (z : Point) : HasFDerivAt X
    (F (z.1,X z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      jac F X z • ContinuousLinearMap.snd ℝ ℝ ℝ) z := by
  have dt := (h.ode z.1 z.2).comp_hasFDerivAt z (hasFDerivAt_fst (𝕜 := ℝ))
  have da := derivative_product (h.continuous_stretch z.2) z
  have j : stretch F X z.2 z = jac F X z := by simp [stretch, jac, primitive]
  rw [j] at da
  apply (dt.add da).congr_of_eventuallyEq
  exact Eventually.of_forall fun w =>
    (sub_eq_iff_eq_add'.mp (h.separation w.1 w.2 z.2))

theorem Flow.speed (h : Flow F X) (z : Point) :
    fderiv ℝ X z (1,0) = F (z.1,X z) := by
  simp [(h.derivative z).fderiv]

theorem Flow.spacing (h : Flow F X) (z : Point) :
    fderiv ℝ X z (0,1) = jac F X z := by
  simp [(h.derivative z).fderiv]

theorem Flow.positive (h : Flow F X) (z : Point) :
    0 < fderiv ℝ X z (0,1) := by
  rw [h.spacing]
  exact Real.exp_pos _

theorem Flow.smooth (h : Flow F X) : ContDiff ℝ ∞ X := by
  apply contDiff_infty.mpr
  intro n
  induction n with
  | zero => simpa [contDiff_zero] using h.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun z => (h.derivative z).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ X = fun z =>
      F (z.1,X z) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      jac F X z • ContinuousLinearMap.snd ℝ ℝ ℝ from funext fun z => (h.derivative z).fderiv]
    have hg := contDiff_fst.prodMk ih
    have c : ContDiff ℝ n (fun z : Point => F (z.1,X z)) :=
      (contDiff_infty.mp h.global.smooth n).comp hg
    have j : ContDiff ℝ n (jac F X) :=
      (smooth_primitive ((contDiff_infty.mp h.global.smooth_dx n).comp hg)).exp
    exact (c.smul contDiff_const).add (j.smul contDiff_const)

end
end MHDFourCusp.PlaneFlow

