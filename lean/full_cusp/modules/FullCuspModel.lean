import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovering the entire contact surface from first-contact problems

The physical time at the last slice of clock p is
  H(p,y) = s(p) (1 + q(y) + ⟪p,v(y)⟫).
Here y is transverse position and s(p) is the lifespan in the new
clock. All the slopes p lie in a fixed closed ball. Only a single
first contact c(p) needs to be selected in each clock.

The main point of the argument is that one does not have to assume
continuity of the choices c(p), differentiability of the first time,
or an a priori graph of physical singular times. The comparison
estimate at the contact of a second clock suffices. Below we derive
it from estimates on the spacings of overlapping solutions.
-/
namespace Cusp.FullCover
noncomputable section

open Set Metric Filter
open scoped Topology
open scoped RealInnerProductSpace

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rate (q : Y → ℝ) (v : Y → E) (p : E) (y : Y) : ℝ :=
  1 + q y + ⟪p, v y⟫

def height (q : Y → ℝ) (v : Y → E) (s : E → ℝ) (p : E) (y : Y) : ℝ :=
  s p * rate q v p y

/-- Conditions on the clocks alone. An outer slope raises the time
at some point by more than the width of the comparison window. -/
structure Clocks (q : Y → ℝ) (v : Y → E) (y₀ : Y) (R lo hi : ℝ) : Prop where
  radius : 0 < R
  start : 0 < lo
  order : lo ≤ hi
  at_zero : q y₀ = 0
  target : v y₀ = 0
  penalty : ∀ y, q y ≤ 0
  bounded : ∀ y, ‖v y‖ ≤ 2
  forward : ∀ p, ‖p‖ ≤ R → ∀ y, 1/2 ≤ rate q v p y
  boundary : ∀ p, ‖p‖ = R → ∃ y, hi < lo * rate q v p y
  distinguish : ∀ y, v y = 0 → lo ≤ hi * (1 + q y) → q y = 0

/-- The field is classical below each last slice. At the selected
contact of clock r the top of clock p must stay below that of r.
The quantitative version measures the resulting loss in time. -/
structure LastSlices (q : Y → ℝ) (v : Y → E) (s : E → ℝ)
    (c : E → Y) (R lo hi : ℝ) : Prop where
  first : ∀ p, ‖p‖ ≤ R → lo ≤ height q v s p (c p)
  short : ∀ p, ‖p‖ ≤ R → ∀ y, height q v s p y ≤ hi
  gap : ∃ C > 0, ∀ p, ‖p‖ ≤ R → ∀ r, ‖r‖ ≤ R →
    ‖v (c p) - v (c r)‖ ^ 2 ≤ C * (height q v s r (c r) - height q v s p (c r))

variable {q : Y → ℝ} {v : Y → E} {s : E → ℝ} {c : E → Y}
  {y₀ : Y} {R lo hi : ℝ}

theorem Clocks.positive (h : Clocks q v y₀ R lo hi) {p : E} (hp : ‖p‖ ≤ R) (y : Y) :
    0 < rate q v p y :=
  lt_of_lt_of_le (by norm_num) (h.forward p hp y)

theorem Clocks.normalization (h : Clocks q v y₀ R lo hi) (p : E) :
    rate q v p y₀ = 1 := by
  simp [rate,h.at_zero,h.target]

theorem LastSlices.clock_bounds (h : LastSlices q v s c R lo hi)
    (d : Clocks q v y₀ R lo hi) {p : E} (hp : ‖p‖ ≤ R) :
    0 < s p ∧ s p ≤ hi := by
  have pos := d.start.trans_le (h.first p hp)
  have short := h.short p hp y₀
  rw [height,d.normalization,mul_one] at short
  exact ⟨pos_of_mul_pos_left pos (d.positive hp _).le,short⟩

theorem LastSlices.no_crossing (h : LastSlices q v s c R lo hi)
    {p r : E} (hp : ‖p‖ ≤ R) (hr : ‖r‖ ≤ R) :
    height q v s p (c r) ≤ height q v s r (c r) := by
  obtain ⟨C,hC,hg⟩ := h.gap
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((sq_nonneg _).trans (hg p hp r hr)) hC)

/-- An upper bound in one direction uses only the contact of r. -/
theorem LastSlices.one_sided (h : LastSlices q v s c R lo hi)
    (d : Clocks q v y₀ R lo hi) {p r : E} (hp : ‖p‖ ≤ R) (hr : ‖r‖ ≤ R) :
    s p - s r ≤ 4 * hi * ‖p-r‖ := by
  have top := h.no_crossing hp hr
  have h₁ := h.clock_bounds d hp
  have h₂ := d.forward r hr (c r)
  have gap : rate q v r (c r) - rate q v p (c r) ≤ ‖p-r‖ * 2 := by
    have cmp := (le_abs_self _).trans (abs_real_inner_le_norm (r-p) (v (c r)))
    rw [inner_sub_left,norm_sub_rev] at cmp
    unfold rate
    linarith only [cmp, mul_le_mul_of_nonneg_left (d.bounded (c r)) (norm_nonneg (p-r))]
  have hh : 0 ≤ hi := d.start.le.trans d.order
  rcases le_total (s p) (s r) with small|large
  · exact (sub_nonpos.mpr small).trans (by positivity)
  have upper := (mul_le_mul_of_nonneg_left gap h₁.1.le).trans
    (mul_le_mul_of_nonneg_right h₁.2 (by positivity))
  unfold height at top
  linarith only [top,upper,mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr large)]

theorem LastSlices.continuous (h : LastSlices q v s c R lo hi)
    (d : Clocks q v y₀ R lo hi) :
    ContinuousOn s (closedBall 0 R) := by
  refine Metric.continuousOn_iff.mpr ?_
  intro r hr ε hε
  have hr' : ‖r‖ ≤ R := by simpa [Metric.mem_closedBall] using hr
  have hh : 0 < hi := d.start.trans_le d.order
  refine ⟨ε/(4*hi),by positivity,?_⟩
  intro p hp close
  have hp' : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall] using hp
  rw [dist_eq_norm] at close
  rw [Real.dist_eq]
  have hlt := (lt_div_iff₀ (by positivity : 0 < 4*hi)).mp close
  have A := h.one_sided d hp' hr'
  have B := h.one_sided d hr' hp'
  rw [norm_sub_rev] at B
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem LastSlices.max_slope [FiniteDimensional ℝ E] (h : LastSlices q v s c R lo hi)
    (d : Clocks q v y₀ R lo hi) :
    ∃ p, ‖p‖ < R ∧ ∀ r, ‖r‖ ≤ R → s r ≤ s p := by
  obtain ⟨p,hp,maximal⟩ := (isCompact_closedBall (0 : E) R).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr d.radius.le) (h.continuous d)
  have hp' : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall] using hp
  have peak (r : E) (hr : ‖r‖ ≤ R) : s r ≤ s p :=
    maximal (show r ∈ closedBall (0 : E) R by simpa [Metric.mem_closedBall] using hr)
  refine ⟨p,lt_of_le_of_ne hp' ?_,peak⟩
  intro he
  obtain ⟨y,bad⟩ := d.boundary p he
  have hz : ‖(0 : E)‖ ≤ R := by simpa using d.radius.le
  have base := h.first 0 hz
  have hf : rate q v 0 (c 0) ≤ 1 := by simpa [rate] using d.penalty (c 0)
  have low : lo ≤ s p := base.trans ((mul_le_of_le_one_right
    (h.clock_bounds d hz).1.le hf).trans (peak 0 hz))
  exact (not_le.mpr bad) ((mul_le_mul_of_nonneg_right low (d.positive hp' y).le).trans
    (h.short p hp' y))

/-- Test the optimum against p minus a small multiple of the contact vector.
A quadratic loss at the competing contact forces the vector to vanish. -/
theorem LastSlices.stationary (h : LastSlices q v s c R lo hi)
    (d : Clocks q v y₀ R lo hi) {p : E} (hp : ‖p‖ < R)
    (peak : ∀ r, ‖r‖ ≤ R → s r ≤ s p) : v (c p) = 0 := by
  obtain ⟨C,hC,cmp⟩ := h.gap
  have pos := (h.clock_bounds d hp.le).1
  obtain ⟨δ,hδ,small⟩ := exists_between (show (0:ℝ) <
      min ((R-‖p‖)/2) (1/(C*s p)) from lt_min (by linarith) (by positivity))
  obtain ⟨δ₁,δ₂⟩ := lt_min_iff.mp small
  let r := p - δ • v (c p)
  have hr : ‖r‖ ≤ R := by
    apply (norm_sub_le p (δ • v (c p))).trans
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ]
    linarith only [δ₁,mul_le_mul_of_nonneg_left (d.bounded (c p)) hδ.le]
  have last : height q v s r (c r) ≤ s p * rate q v r (c r) :=
    mul_le_mul_of_nonneg_right (peak r hr) (d.positive hr _).le
  have diff : rate q v r (c r) - rate q v p (c r) = -δ * ⟪v (c p),v (c r)⟫ := by
    simp only [rate,r,inner_sub_left,real_inner_smul_left]
    ring
  have gap : ‖v (c p)-v (c r)‖ ^ 2 ≤ -(δ*(C*s p))*⟪v (c p),v (c r)⟫ := by
    refine (cmp p hp.le r hr).trans ((mul_le_mul_of_nonneg_left
      (sub_le_sub_right last _) hC.le).trans ?_)
    rw [height,← mul_sub,diff]
    exact le_of_eq (by ring)
  have mulbound := (lt_div_iff₀ (by positivity : 0 < C*s p)).mp δ₂
  have sign : ⟪v (c p),v (c r)⟫ ≤ 0 := by
    by_contra! gt
    have neg : -(δ*(C*s p)) < 0 := neg_neg_of_pos (by positivity)
    exact (not_le.mpr (mul_neg_of_neg_of_pos neg gt)) ((sq_nonneg _).trans gap)
  rw [norm_sub_sq_real] at gap
  have nv : ‖v (c p)‖^2 ≤ 0 := by
    linarith only [gap,sign,sq_nonneg ‖v (c r)‖,
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr mulbound.le) sign]
  exact norm_eq_zero.mp (by nlinarith only [nv,norm_nonneg (v (c p))])

/-- Every prescribed transverse point is realized by a first contact. -/
theorem cover [FiniteDimensional ℝ E] (d : Clocks q v y₀ R lo hi)
    (h : LastSlices q v s c R lo hi) :
    ∃ p, ‖p‖ < R ∧ v (c p) = 0 ∧ q (c p) = 0 ∧ ∀ r, ‖r‖ ≤ R → s r ≤ s p := by
  obtain ⟨p,hp,peak⟩ := h.max_slope d
  have zero := h.stationary d hp peak
  have upper := mul_le_mul_of_nonneg_right (h.clock_bounds d hp.le).2
    (d.positive hp.le (c p)).le
  have lower := (h.first p hp.le).trans upper
  simp only [rate,zero,inner_zero_right,add_zero] at lower
  exact ⟨p,hp,zero,d.distinguish _ zero lower,peak⟩


abbrev Slope := EuclideanSpace ℝ (Fin 2)
abbrev Angles := Fin 2 → ℝ

def qCos (κ : ℝ) (y : Angles) : ℝ :=
  -κ * ((1-Real.cos (y 0))+(1-Real.cos (y 1)))

def vSin (y : Angles) : Slope :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => Real.sin (y i))

@[simp] theorem vSin_apply (y : Angles) (i : Fin 2) :
    vSin y i = Real.sin (y i) := rfl

theorem dot (x y : Slope) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 := by
  rw [PiLp.inner_apply,Fin.sum_univ_two]
  simp
  ring

theorem norm_sq (x : Slope) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,dot]
  ring

/-! The two-angle clock family. A single-coordinate test at angle
π/6 is enough for the boundary and localization estimates. -/

variable {κ : ℝ}

theorem vSin_norm (y : Angles) : ‖vSin y‖ ≤ 2 := by
  have sq := norm_sq (vSin y)
  simp only [vSin_apply] at sq
  nlinarith only [sq,Real.sin_sq_le_one (y 0),Real.sin_sq_le_one (y 1)]

theorem qCos_nonpos (hκ : 0 < κ) (y : Angles) : qCos κ y ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le)
  linarith [Real.cos_le_one (y 0),Real.cos_le_one (y 1)]

theorem torus_rate (hκ : 0 < κ) (sm : κ ≤ 1/12)
    {p : Slope} (hp : ‖p‖ ≤ κ) (y : Angles) :
    1/2 ≤ rate (qCos κ) vSin p y ∧ rate (qCos κ) vSin p y ≤ 2 := by
  have bound : |⟪p,vSin y⟫| ≤ κ*2 :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hp (vSin_norm y) (norm_nonneg _) hκ.le)
  have lower : -κ*4 ≤ qCos κ y := by
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hκ.le)
    linarith [Real.neg_one_le_cos (y 0),Real.neg_one_le_cos (y 1)]
  unfold rate
  constructor <;> linarith only [sm,lower,abs_le.mp bound,qCos_nonpos hκ y]

def testAngle (x : ℝ) : ℝ := if 0 ≤ x then Real.pi / 6 else -(Real.pi / 6)

theorem testAngle_gain (hκ : 0 < κ) (x : ℝ) :
    4/5*κ + |x|/2 ≤ κ*Real.cos (testAngle x) + x*Real.sin (testAngle x) := by
  have sqrt : 8/5 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold testAngle
  split
  · rename_i h
    rw [abs_of_nonneg h,Real.cos_pi_div_six,Real.sin_pi_div_six]
    linarith only [mul_le_mul_of_nonneg_left sqrt hκ.le]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),Real.cos_neg,Real.sin_neg,
      Real.cos_pi_div_six,Real.sin_pi_div_six]
    linarith only [mul_le_mul_of_nonneg_left sqrt hκ.le]

theorem rate_update (κ : ℝ) (p : Slope) (y : Angles) (i : Fin 2) (z : ℝ) :
    rate (qCos κ) vSin p (Function.update y i z) - rate (qCos κ) vSin p y =
    κ*Real.cos z + p i*Real.sin z - (κ*Real.cos (y i) + p i*Real.sin (y i)) := by
  revert i
  rw [Fin.forall_fin_two]
  constructor <;> simp [rate,qCos,dot] <;> ring

theorem one_coord {p : Slope} (hκ : 0 < κ) (hp : ‖p‖ = κ) :
    ∃ i, κ/2 ≤ |p i| := by
  by_contra! bad
  have sq (i : Fin 2) : (p i)^2 < (κ/2)^2 := by
    rw [← sq_abs]
    exact sq_lt_sq' (by linarith [abs_nonneg (p i)]) (bad i)
  have hh := norm_sq p
  rw [hp] at hh
  nlinarith only [hh,sq 0,sq 1,sq_pos_of_pos hκ]

theorem outer_test (hκ : 0 < κ) (hlo : 0 < lo) (narrow : hi < lo*(1+κ/20))
    {p : Slope} (hp : ‖p‖ = κ) :
    ∃ y, hi < lo * rate (qCos κ) vSin p y := by
  obtain ⟨i,large⟩ := one_coord hκ hp
  refine ⟨Function.update (0 : Angles) i (testAngle (p i)),narrow.trans_le ?_⟩
  apply mul_le_mul_of_nonneg_left _ hlo.le
  have cmp := rate_update κ p 0 i (testAngle (p i))
  have base : rate (qCos κ) vSin p 0 = 1 := by simp [rate,qCos,dot]
  rw [base] at cmp
  simp only [Pi.zero_apply,Real.cos_zero,Real.sin_zero,mul_zero,mul_one] at cmp
  linarith only [cmp,large,testAngle_gain hκ (p i)]

theorem sin_zero {y : Angles} (zero : vSin y = 0) (i : Fin 2) :
    Real.sin (y i) = 0 := by
  have ev := congrArg (fun z : Slope => z i) zero
  exact ev

theorem sin_cos_zero {y : Angles} (zero : vSin y = 0) (i : Fin 2) :
    Real.cos (y i) = 1 ∨ Real.cos (y i) = -1 := by
  apply sq_eq_one_iff.mp
  simpa [sin_zero zero i] using Real.sin_sq_add_cos_sq (y i)

theorem torus_clocks (hκ : 0 < κ) (sm : κ ≤ 1/12) (hlo : 0 < lo) (hord : lo ≤ hi)
    (narrow : hi < lo*(1+κ/20)) :
    Clocks (qCos κ) vSin 0 κ lo hi := by
  refine ⟨hκ,hlo,hord,by simp [qCos],?_,qCos_nonpos hκ,vSin_norm,
    fun _ hp y => (torus_rate hκ sm hp y).1,fun _ hp => outer_test hκ hlo narrow hp,?_⟩
  · apply PiLp.ext
    intro i
    simp [vSin_apply]
  intro y hy bound
  have positive := hlo.trans_le hord
  have lower : -2*κ < qCos κ y := by
    by_contra! bad
    linarith only [bound,narrow,mul_le_mul_of_nonneg_left bad positive.le,
      mul_le_mul_of_nonneg_right hord hκ.le,mul_pos hlo hκ]
  unfold qCos at *
  rcases sin_cos_zero hy 0 with h|h
  · rcases sin_cos_zero hy 1 with g|g
    · simp [h,g]
    · rw [h,g] at lower
      linarith
  · rw [h] at lower
    linarith only [lower,mul_le_mul_of_nonneg_left (Real.cos_le_one (y 1)) hκ.le]

theorem contact_cos {s : Slope → ℝ} {c : Slope → Angles}
    (hκ : 0 < κ) (sm : κ ≤ 1/12) (hlo : 0 < lo) (narrow : hi < lo*(1+κ/20))
    (first : ∀ p, ‖p‖ ≤ κ → lo ≤ height (qCos κ) vSin s p (c p))
    (short : ∀ p, ‖p‖ ≤ κ → ∀ y, height (qCos κ) vSin s p y ≤ hi)
    {p : Slope} (hp : ‖p‖ ≤ κ) (i : Fin 2) : 1/5 ≤ Real.cos (c p i) := by
  have base := first p hp
  unfold height at base
  obtain ⟨forward,upper⟩ := torus_rate hκ sm hp (c p)
  have hs : 0 < s p := pos_of_mul_pos_left (hlo.trans_le base) (by linarith)
  have twice := base.trans (mul_le_mul_of_nonneg_left upper hs.le)
  let trial := Function.update (c p) i (testAngle (p i))
  have dst := short p hp trial
  unfold height at dst
  have score : rate (qCos κ) vSin p trial - rate (qCos κ) vSin p (c p) < κ/10 := by
    apply lt_of_mul_lt_mul_left _ hs.le
    rw [mul_sub]
    linarith only [dst,base,narrow,mul_le_mul_of_nonneg_right twice hκ.le]
  rw [show trial = _ from rfl,rate_update] at score
  have component : |p i| ≤ κ := (PiLp.norm_apply_le p i).trans hp
  have sinbound : p i * Real.sin (c p i) ≤ |p i| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  apply le_of_mul_le_mul_left _ hκ
  linarith only [score,component,sinbound,testAngle_gain hκ (p i)]


/-- Work on the covering space. The result holds modulo both periods. -/
theorem torus_cover {s : Slope → ℝ} {c : Slope → Angles}
    (hκ : 0 < κ) (sm : κ ≤ 1/12) (hlo : 0 < lo) (hord : lo ≤ hi)
    (narrow : hi < lo*(1+κ/20)) (h : LastSlices (qCos κ) vSin s c κ lo hi) :
    ∃ p, ‖p‖ < κ ∧ (∀ i, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = c p i) ∧
      ∀ r, ‖r‖ ≤ κ → s r ≤ s p := by
  obtain ⟨p,hp,_,hz,peak⟩ := cover (torus_clocks hκ sm hlo hord narrow) h
  refine ⟨p,hp,?_,peak⟩
  have zero := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hκ.ne')
  intro i
  apply (Real.cos_eq_one_iff _).mp
  have both : ∀ j, Real.cos (c p j) = 1 := by
    rw [Fin.forall_fin_two]
    constructor <;> linarith only [zero,Real.cos_le_one (c p 0),Real.cos_le_one (c p 1)]
  exact both i

/-- For representatives in the centered period cell the contact occurs
exactly at the origin. -/
theorem centered_cover {s : Slope → ℝ} {c : Slope → Angles}
    (hκ : 0 < κ) (sm : κ ≤ 1/12) (hlo : 0 < lo) (hord : lo ≤ hi)
    (narrow : hi < lo*(1+κ/20)) (h : LastSlices (qCos κ) vSin s c κ lo hi)
    (rep : ∀ p, ‖p‖ ≤ κ → ∀ i, |c p i| ≤ Real.pi) :
    ∃ p, ‖p‖ < κ ∧ c p = 0 ∧ ∀ r, ‖r‖ ≤ κ → s r ≤ s p := by
  obtain ⟨p,hp,per,peak⟩ := torus_cover hκ sm hlo hord narrow h
  refine ⟨p,hp,?_,peak⟩
  funext i
  change c p i = 0
  have cos : Real.cos (c p i) = 1 := (Real.cos_eq_one_iff _).mpr (per i)
  by_contra bad
  have lt := Real.strictAntiOn_cos ⟨le_rfl,Real.pi_pos.le⟩
    ⟨abs_nonneg (c p i),rep p hp.le i⟩ (abs_pos.mpr bad)
  rcases le_total 0 (c p i) with hpos|hneg
  · rw [abs_of_nonneg hpos,Real.cos_zero,cos] at lt
    exact lt_irrefl _ lt
  · rw [abs_of_nonpos hneg,Real.cos_neg,Real.cos_zero,cos] at lt
    exact lt_irrefl _ lt

/-! The reduced spacing m is the minimum of the label Jacobian on one
transverse line. The last slice of each clock lies above t₀. All
comparisons of m on different clocks are made in physical time. -/

structure Incoming (q : Y → ℝ) (v : Y → E) (s : E → ℝ) (c : E → Y)
    (m : E → Y → ℝ → ℝ) (R t₀ a b : ℝ) : Prop where
  slow : 0 < a
  fast : 0 < b
  start : ∀ p, ‖p‖ ≤ R → ∀ y, t₀ < height q v s p y
  continuous : ∀ p, ‖p‖ ≤ R → ∀ y,
    ContinuousOn (m p y) (Icc t₀ (height q v s p y))
  compression : ∀ p, ‖p‖ ≤ R → ∀ y, ∀ t ∈ Icc t₀ (height q v s p y),
    m p y t - m p y (height q v s p y) ∈
      Icc (a*(height q v s p y - t)) (b*(height q v s p y - t))
  terminal : ∀ p, ‖p‖ ≤ R → ∀ y, 0 ≤ m p y (height q v s p y)
  contact : ∀ p, ‖p‖ ≤ R → m p (c p) (height q v s p (c p)) = 0
  agree : ∀ p, ‖p‖ ≤ R → ∀ r, ‖r‖ ≤ R → ∀ y, ∀ t, t₀ < t →
    t < height q v s p y → t < height q v s r y → m p y t = m r y t

/-- The untilted reference clock is known through its first physical
singular time lo. Its remaining spacing at lo fixes the upper endpoint hi. -/
structure Baseline (q : Y → ℝ) (v : Y → E) (s : E → ℝ)
    (m : E → Y → ℝ → ℝ) (m₀ : Y → ℝ → ℝ) (R lo hi t₀ a : ℝ) : Prop where
  order : lo ≤ hi
  initial : t₀ < lo
  continuous : ∀ y, ContinuousOn (m₀ y) (Icc t₀ lo)
  positive : ∀ y, ∀ t ∈ Ioo t₀ lo, 0 < m₀ y t
  small : ∀ y, m₀ y lo ≤ a*(hi-lo)
  agree : ∀ p, ‖p‖ ≤ R → ∀ y, ∀ t, t₀ < t → t < height q v s p y → t < lo →
    m p y t = m₀ y t

structure Spacing (q : Y → ℝ) (v : Y → E) (s : E → ℝ) (c : E → Y)
    (m : E → Y → ℝ → ℝ) (R lo hi t₀ a b : ℝ) : Prop
    extends Incoming q v s c m R t₀ a b where
  order : lo ≤ hi
  initial : t₀ ≤ lo
  first : ∀ p, ‖p‖ ≤ R → lo ≤ height q v s p (c p)
  baseline : ∀ p, ‖p‖ ≤ R → ∀ y, lo ≤ height q v s p y → m p y lo ≤ a*(hi-lo)

variable {m : E → Y → ℝ → ℝ} {m₀ : Y → ℝ → ℝ} {t₀ a b : ℝ}

/-- The open overlap determines the trace of both functions at the
lower of the two top times. -/
theorem overlap_trace {f g : ℝ → ℝ} {z w : ℝ} (start : t₀ < z) (order : z ≤ w)
    (hf : ContinuousOn f (Icc t₀ z)) (hg : ContinuousOn g (Icc t₀ w))
    (eq : ∀ t, t₀ < t → t < z → t < w → f t = g t) : f z = g z := by
  have live : z ∈ Icc t₀ z := ⟨start.le,le_rfl⟩
  have hs : z ∈ closure (Ioo t₀ z) := by rw [closure_Ioo start.ne]; exact live
  haveI : (𝓝[Ioo t₀ z] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hs
  have a₁ : Tendsto f (𝓝[Ioo t₀ z] z) (𝓝 (f z)) :=
    (hf z live).mono Ioo_subset_Icc_self
  have a₂ : Tendsto g (𝓝[Ioo t₀ z] z) (𝓝 (g z)) :=
    ((hg.mono (Icc_subset_Icc_right order)) z live).mono Ioo_subset_Icc_self
  refine tendsto_nhds_unique a₁ (a₂.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (eq t ht.1 ht.2 (ht.2.trans_le order)).symm

/-- If a tilted contact occurred strictly before lo, agreement would
force the untilted spacing to vanish at an interior point. -/
theorem Incoming.spacing (h : Incoming q v s c m R t₀ a b)
    (base : Baseline q v s m m₀ R lo hi t₀ a) :
    Spacing q v s c m R lo hi t₀ a b := by
  refine ⟨h,base.order,base.initial.le,?_,?_⟩
  · intro p hp
    by_contra! early
    have eq := overlap_trace (h.start p hp (c p)) early.le (h.continuous p hp _)
      (base.continuous _) (base.agree p hp _)
    rw [h.contact p hp] at eq
    exact (base.positive _ _ ⟨h.start p hp _,early⟩).ne eq
  · intro p hp y live
    have eq := overlap_trace base.initial live (base.continuous y) (h.continuous p hp y)
      (fun t t1 t2 t3 => (base.agree p hp y t t1 t3 t2).symm)
    rw [← eq]
    exact base.small y

/-- An alternative to comparing the two minimizing labels. Use this
when the reduced spacing itself is differentiable. -/
theorem drop_of_derivative {z : ℝ} {f : ℝ → ℝ}
    (cont : ContinuousOn f (Icc t₀ z))
    (compression : ∀ t ∈ Ioo t₀ z,
      DifferentiableAt ℝ f t ∧ deriv f t ∈ Icc (-b) (-a))
    {t : ℝ} (ht : t ∈ Icc t₀ z) :
    f t - f z ∈ Icc (a*(z-t)) (b*(z-t)) := by
  rcases ht.2.eq_or_lt with equal|lt
  · simp [equal]
  have diff : DifferentiableOn ℝ f (Ioo t z) := by
    intro u hu
    exact (compression u ⟨ht.1.trans_lt hu.1,hu.2⟩).1.differentiableWithinAt
  obtain ⟨u,hu,slope⟩ := exists_deriv_eq_slope f lt
    (cont.mono (Icc_subset_Icc ht.1 le_rfl)) diff
  have bounds := (compression u ⟨ht.1.trans_lt hu.1,hu.2⟩).2
  rw [slope] at bounds
  have pos := sub_pos.mpr lt
  constructor
  · linarith only [(div_le_iff₀ pos).mp bounds.2]
  · linarith only [(le_div_iff₀ pos).mp bounds.1]

theorem Spacing.decay (h : Spacing q v s c m R lo hi t₀ a b)
    {p : E} (hp : ‖p‖ ≤ R) {y : Y} {t : ℝ} (ht : t ∈ Icc t₀ (height q v s p y)) :
    m p y t - m p y (height q v s p y) ∈
      Icc (a*(height q v s p y - t)) (b*(height q v s p y - t)) :=
  h.compression p hp y t ht

theorem Spacing.short (h : Spacing q v s c m R lo hi t₀ a b)
    (p : E) (hp : ‖p‖ ≤ R) (y : Y) : height q v s p y ≤ hi := by
  rcases le_total (height q v s p y) lo with done|live
  · exact done.trans h.order
  have decay := h.decay hp (y := y) (t := lo) ⟨h.initial,live⟩
  apply le_of_mul_le_mul_left _ h.slow
  linarith only [decay.1,h.terminal p hp y,h.baseline p hp y live]

theorem Spacing.positive (h : Spacing q v s c m R lo hi t₀ a b)
    {p : E} (hp : ‖p‖ ≤ R) {y : Y} {t : ℝ} (ht : t ∈ Ico t₀ (height q v s p y)) :
    0 < m p y t := by
  have decay := h.decay hp (y := y) (t := t) ⟨ht.1,ht.2.le⟩
  linarith only [decay.1,h.terminal p hp y,mul_pos h.slow (sub_pos.mpr ht.2)]

/-- Agreement on a common open interval already fixes both one-sided
traces at the lower of its two terminal heights. -/
theorem Spacing.closed_agreement (h : Spacing q v s c m R lo hi t₀ a b)
    {p r : E} (hp : ‖p‖ ≤ R) (hr : ‖r‖ ≤ R) {y : Y}
    (order : height q v s p y ≤ height q v s r y) :
    m p y (height q v s p y) = m r y (height q v s p y) := by
  exact overlap_trace (h.start p hp y) order (h.continuous p hp y)
    (h.continuous r hr y) (h.agree p hp r hr y)

theorem Spacing.no_crossing (h : Spacing q v s c m R lo hi t₀ a b)
    {p r : E} (hp : ‖p‖ ≤ R) (hr : ‖r‖ ≤ R) :
    height q v s p (c r) ≤ height q v s r (c r) := by
  by_contra! crossed
  have pos := h.positive hp (y := c r) ⟨(h.start r hr (c r)).le,crossed⟩
  rw [← h.closed_agreement hr hp crossed.le,h.contact r hr] at pos
  exact lt_irrefl _ pos

/-- Quantitative comparison at a contact of the second clock. -/
theorem Spacing.contact_bound (h : Spacing q v s c m R lo hi t₀ a b)
    {p r : E} (hp : ‖p‖ ≤ R) (hr : ‖r‖ ≤ R) :
    m p (c r) (height q v s p (c r)) ≤
      b * (height q v s r (c r) - height q v s p (c r)) := by
  have order := h.no_crossing hp hr
  have decay := (h.decay hr (y := c r) ⟨(h.start p hp (c r)).le,order⟩).2
  rw [h.contact r hr,sub_zero,← h.closed_agreement hp hr order] at decay
  exact decay

theorem Spacing.lastSlices (h : Spacing q v s c m R lo hi t₀ a b)
    (sep : ∃ L > 0, ∀ p, ‖p‖ ≤ R → ∀ r, ‖r‖ ≤ R →
       ‖v (c p) - v (c r)‖ ^ 2 ≤ L * m p (c r) (height q v s p (c r))) :
    LastSlices q v s c R lo hi := by
  obtain ⟨L,hL,well⟩ := sep
  refine ⟨h.first,h.short,L*b,mul_pos hL h.fast,?_⟩
  intro p hp r hr
  rw [mul_assoc]
  exact (well p hp r hr).trans (mul_le_mul_of_nonneg_left (h.contact_bound hp hr) hL.le)


theorem Spacing.half_lower {s : Slope → ℝ} {c : Slope → Angles}
    {m : Slope → Angles → ℝ → ℝ}
    (h : Spacing (qCos κ) vSin s c m κ lo hi t₀ a b)
    (hκ : 0 < κ) (sm : κ ≤ 1/12) (hlo : 0 < lo) (p : Slope) (hp : ‖p‖ ≤ κ) :
    lo/2 ≤ s p := by
  have base := h.first p hp
  unfold height at base
  obtain ⟨forward,upper⟩ := torus_rate hκ sm hp (c p)
  have hs : 0 < s p := pos_of_mul_pos_left (hlo.trans_le base) (by linarith)
  linarith only [base,mul_le_mul_of_nonneg_left upper hs.le]


end
end Cusp.FullCover
#print axioms Cusp.FullCover.cover
#print axioms Cusp.FullCover.torus_cover
#print axioms Cusp.FullCover.centered_cover
#print axioms Cusp.FullCover.contact_cos
#print axioms Cusp.FullCover.Incoming.spacing
#print axioms Cusp.FullCover.Spacing.lastSlices
