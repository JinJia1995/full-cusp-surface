import Commutator
import Column
import Mixed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Exchanging derivatives in the transverse columns

A list α represents a mixed derivative in order of application. In Section 8,
the first time derivative in α can be moved next to the transverse derivative
already in W or K. The value equations then give derivatives indexed by
γ = α - eₜ + eᵧ of two smooth expressions. We work component by component.

The estimates below are on one time slice. The composition estimates at γ
and the bounds on Z and the coefficient error in Section 10 are analytic
inputs. The powers of the minimum spacing are obtained from the lists.
-/

namespace Cusp.Exchange
noncomputable section

open Commutator Weights MeasureTheory
open scoped ContDiff

variable {ι : Type*} [DecidableEq ι] {t y : ι} {α : List ι}
variable {μ s : ℝ}

/-- The direction y is applied first to the time derivative of a value field. -/
def shift (t y : ι) (α : List ι) : List ι := y :: α.erase t

theorem shift_counts (ht : t ∈ α) (hy : y ≠ t) :
    (shift t y α).length = α.length ∧
    (shift t y α).count t + 1 = α.count t := by
  have hn := List.length_pos_of_mem ht
  have hp := List.count_pos_iff.mpr ht
  unfold shift
  rw [List.length_cons, List.length_erase_of_mem ht, List.count_cons_of_ne hy,
    List.count_erase_self]
  omega

def weight (μ s : ℝ) (t : ι) (α : List ι) : ℝ :=
  ρ μ s α.length (α.count t)

theorem weight_pos (hμ : 0 < μ) (s : ℝ) (t : ι) (α : List ι) :
    0 < weight μ s t α :=
  Real.rpow_pos_of_pos hμ _

/-- The time count may be one. Its shifted count can then be zero. -/
theorem weight_shift (ht : t ∈ α) (hy : y ≠ t) (hμ : 0 < μ)
    (hN : 2 ≤ 9/10 * (α.length : ℝ) - 6/5 * s) :
    weight μ s t α = μ ^ (3/10 : ℝ) * weight μ s t (shift t y α) := by
  obtain ⟨hn, hp⟩ := shift_counts ht hy
  unfold weight
  rw [hn, ← hp, Nat.cast_add, Nat.cast_one]
  have hpos : 0 < ρ μ s α.length ((shift t y α).count t) := Real.rpow_pos_of_pos hμ _
  exact (div_eq_iff hpos.ne').mp (transverse_gain hμ hN (Nat.cast_nonneg _))

/-- The positive part in the weight can make the loss smaller at low orders. -/
theorem weight_step (hy : y ≠ t) (hμ : 0 < μ) (h1 : μ ≤ 1) (s : ℝ) (α : List ι) :
    weight μ s t α ≤ μ ^ (-9/10 : ℝ) * weight μ s t (y :: α) := by
  apply (div_le_iff₀ (weight_pos hμ s t (y :: α))).mp
  unfold weight
  rw [List.count_cons_of_ne hy, List.length_cons, Nat.cast_succ, neg_div]
  exact transverse_cost s _ _ hμ h1

section Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- State-valued quantities in this record stand for a fixed component.
The two graphs need not have the same coefficients. -/
structure Graph (E : Type*) where
  U : E → ℝ
  Φ : E → ℝ
  J : E → ℝ
  V : E → ℝ
  σ : E → ℝ
  F : E → ℝ
  G : E → ℝ
  Λ : E → ℝ

def Graph.state (q : Graph E) : E → ℝ := -q.σ * q.F - q.G
def Graph.speed (q : Graph E) : E → ℝ := q.Λ - q.J * q.σ

/-- The two value equations of Section 4. -/
structure Values (e : ι → E) (t : ι) (q : Graph E) : Prop where
  smoothU : ContDiff ℝ ∞ q.U
  smoothΦ : ContDiff ℝ ∞ q.Φ
  dtU : directional e t q.U = q.state
  dtΦ : directional e t q.Φ = q.speed

variable {e : ι → E} {q r : Graph E}

def w (e : ι → E) (y : ι) (α : List ι) (q r : Graph E) : E → ℝ :=
  mixed (directional e) α (directional e y (q.U - r.U))

def k (e : ι → E) (y : ι) (α : List ι) (q r : Graph E) : E → ℝ :=
  mixed (directional e) α (directional e y (q.Φ - r.Φ))

def Y (e : ι → E) (y : ι) (α : List ι) (q r : Graph E) : E → ℝ :=
  w e y α q r - q.V * k e y α q r

/-- Remove a time direction, commute it through the y derivative and
substitute the two time derivatives before making any estimate. -/
theorem exchange (ht : t ∈ α) (y : ι) {f g a b : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (ha : directional e t f = a) (hb : directional e t g = b) :
    mixed (directional e) α (directional e y (f - g)) =
      mixed (directional e) (shift t y α) (a - b) := by
  have he : directional e t (f - g) = a - b := by
    rw [← ha, ← hb]
    funext x
    unfold directional
    rw [fderiv_sub' ((contDiff_infty_iff_fderiv.mp hf).1 x)
      ((contDiff_infty_iff_fderiv.mp hg).1 x)]
    rfl
  have hs : ContDiff ℝ ∞ (f - g) := hf.sub hg
  have hd := smooth_rules e
  rw [← restore hd ht (hd.stable y hs), hd.swap t y hs, he, shift, mixed]

/-- In the last identity V is outside the derivative. In particular no term
involves differentiating V times the derivative of the position difference. -/
theorem column_identity (hq : Values e t q) (hr : Values e t r)
    (ht : t ∈ α) (y : ι) :
    w e y α q r = mixed (directional e) (shift t y α) (q.state - r.state) ∧
    k e y α q r = mixed (directional e) (shift t y α) (q.speed - r.speed) ∧
    Y e y α q r = mixed (directional e) (shift t y α) (q.state - r.state) -
      q.V * mixed (directional e) (shift t y α) (q.speed - r.speed) := by
  have hw := exchange ht y hq.smoothU hr.smoothU hq.dtU hr.dtU
  have hk := exchange ht y hq.smoothΦ hr.smoothΦ hq.dtΦ hr.dtΦ
  exact ⟨hw, hk, by rw [Y, w, k, hw, hk]⟩

end Values

section Slice

variable {Ω A B : Type*} [MeasurableSpace Ω]
variable {m : Measure Ω} {J : Ω → ℝ}

/-- The square root of the integral of J times the squared norm. -/
def size {X : Type*} [NormedAddCommGroup X] (m : Measure Ω) (J : Ω → ℝ)
    (f : Ω → X) : ℝ := Real.sqrt (∫ z, J z * ‖f z‖ ^ 2 ∂m)

variable [NormedAddCommGroup A] [NormedAddCommGroup B]

theorem size_sq (hJ : ∀ᵐ z ∂m, 0 ≤ J z) (f : Ω → A) :
    size m J f ^ 2 = ∫ z, J z * ‖f z‖ ^ 2 ∂m :=
  Real.sq_sqrt (integral_nonneg_of_ae (hJ.mono fun _ hj => mul_nonneg hj (sq_nonneg _)))

/-- A two-term estimate on a single slice, valid even if a norm vanishes.
The same lemma handles the bounded coefficient V and the error T. -/
theorem two_terms {f g : Ω → A} {u : Ω → B} {L : ℝ}
    (hJ : ∀ᵐ z ∂m, 0 ≤ J z) (hL : 0 ≤ L)
    (hf : ∀ᵐ z ∂m, ‖f z‖ ≤ ‖g z‖ + L * ‖u z‖)
    (ig : Integrable (fun z => J z * ‖g z‖ ^ 2) m)
    (iu : Integrable (fun z => J z * ‖u z‖ ^ 2) m)
    (iF : Integrable (fun z => J z * ‖f z‖ ^ 2) m) :
    size m J f ≤ 2 * (size m J g + L * size m J u) := by
  have hp : ∀ᵐ z ∂m, J z * ‖f z‖ ^ 2 ≤
      2 * (J z * ‖g z‖ ^ 2) + (2 * L^2) * (J z * ‖u z‖ ^ 2) := by
    filter_upwards [hJ, hf] with z hj hz
    have hs := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have hsq : ‖f z‖ ^ 2 ≤ 2 * ‖g z‖ ^ 2 + (2 * L^2) * ‖u z‖ ^ 2 := by
      linarith only [hs, sq_nonneg (‖g z‖ - L * ‖u z‖)]
    linarith only [mul_le_mul_of_nonneg_left hsq hj]
  have h := integral_mono_ae iF ((ig.const_mul 2).add (iu.const_mul (2 * L^2))) hp
  rw [integral_add' (ig.const_mul 2) (iu.const_mul (2 * L^2)), integral_const_mul,
    integral_const_mul, ← size_sq hJ f, ← size_sq hJ g, ← size_sq hJ u] at h
  have hg : 0 ≤ size m J g := Real.sqrt_nonneg _
  have hu : 0 ≤ size m J u := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [h, sq_nonneg (size m J g), sq_nonneg (L * size m J u),
    mul_nonneg hg (mul_nonneg hL hu)]

end Slice

section Gain

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {e : ι → E} {q r : Graph E} {m : Measure Ω} {F L : ℝ}

/-- Section 8, on a time slice parametrized by X. The bound F can include
the common composition constant at order N. We require that bound only at
the shifted index, on the two differences of the right sides of the value
equations. The last estimate uses the bound on V at the same time. -/
theorem Y_gain (X : Ω → E) (hq : Values e t q) (hr : Values e t r)
    (ht : t ∈ α) (hy : y ≠ t) (hμ : 0 < μ)
    {d : ℕ} (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (α.length : ℝ))
    (hJ : ∀ᵐ z ∂m, 0 ≤ q.J (X z)) (hL : 0 ≤ L) (hV : ∀ᵐ z ∂m, ‖q.V (X z)‖ ≤ L)
    (iw : Integrable (fun z => q.J (X z) * ‖w e y α q r (X z)‖ ^ 2) m)
    (ik : Integrable (fun z => q.J (X z) * ‖k e y α q r (X z)‖ ^ 2) m)
    (iY : Integrable (fun z => q.J (X z) * ‖Y e y α q r (X z)‖ ^ 2) m)
    (hU : weight μ (s₀ d) t (shift t y α) * size m (q.J ∘ X)
      (mixed (directional e) (shift t y α) (q.state - r.state) ∘ X) ≤ F)
    (hΦ : weight μ (s₀ d) t (shift t y α) * size m (q.J ∘ X)
      (mixed (directional e) (shift t y α) (q.speed - r.speed) ∘ X) ≤ F) :
    weight μ (s₀ d) t α * size m (q.J ∘ X) (w e y α q r ∘ X) ≤ μ ^ (3/10 : ℝ) * F ∧
    weight μ (s₀ d) t α * size m (q.J ∘ X) (k e y α q r ∘ X) ≤ μ ^ (3/10 : ℝ) * F ∧
    weight μ (s₀ d) t α * size m (q.J ∘ X) (Y e y α q r ∘ X) ≤
      μ ^ (3/10 : ℝ) * (2 * (F + L * F)) := by
  obtain ⟨hw, hk, _⟩ := column_identity hq hr ht y
  rw [← hw] at hU
  rw [← hk] at hΦ
  have hrate := weight_shift ht hy hμ (top_threshold hd hN)
  have hpos := (Real.rpow_pos_of_pos hμ (3/10 : ℝ)).le
  have hp : ∀ᵐ z ∂m, ‖Y e y α q r (X z)‖ ≤
      ‖w e y α q r (X z)‖ + L * ‖k e y α q r (X z)‖ := by
    filter_upwards [hV] with z hv
    simp only [Y, Pi.sub_apply, Pi.mul_apply]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  have hbound := two_terms (J := q.J ∘ X) (f := Y e y α q r ∘ X)
    (g := w e y α q r ∘ X) (u := k e y α q r ∘ X) hJ hL hp iw ik iY
  rw [hrate, mul_assoc, mul_assoc, mul_assoc]
  refine ⟨mul_le_mul_of_nonneg_left hU hpos, mul_le_mul_of_nonneg_left hΦ hpos,
    mul_le_mul_of_nonneg_left ?_ hpos⟩
  have h₁ := mul_le_mul_of_nonneg_left hbound (weight_pos hμ (s₀ d) t (shift t y α)).le
  linarith only [h₁, hU, mul_le_mul_of_nonneg_left hΦ hL]

/-- Convert the preceding bound to the square integral used in the mixed
pairing of Section 9. The exponent 3/5 arises by squaring the gain 3/10. -/
theorem gain_square {J f : Ω → ℝ} {a : ℝ}
    (hJ : ∀ᵐ z ∂m, 0 ≤ J z) (ha : 0 ≤ a) (hμ : 0 < μ)
    (h : a * size m J f ≤ μ ^ (3/10 : ℝ) * F) :
    (∫ z, J z * (a * f z) ^ 2 ∂m) ≤ μ ^ (3/5 : ℝ) * F ^ 2 := by
  have he : size m J f ^ 2 = ∫ z, J z * f z ^ 2 ∂m := by
    rw [size_sq hJ]
    simp only [Real.norm_eq_abs, sq_abs]
  calc
    _ = (a * size m J f)^2 := by
      rw [mul_pow, he, ← integral_const_mul]
      congr 1
      funext z
      ring
    _ ≤ (μ ^ (3/10 : ℝ) * F)^2 :=
      pow_le_pow_left₀ (mul_nonneg ha (Real.sqrt_nonneg _)) h 2
    _ = _ := by
      rw [mul_pow, sq (μ ^ (3/10 : ℝ)), ← Real.rpow_add hμ,
        show (3/10 : ℝ) + 3/10 = 3/5 by norm_num]

/-- Section 9, with the weight already included in Z. The shifted
composition bounds yield the power -7/10 in the mixed integral. The
integrability of the product is part of the conclusion. -/
theorem mixed_from_values (X : Ω → E) (hq : Values e t q) (hr : Values e t r)
    (ht : t ∈ α) (hy : y ≠ t) (hμ : 0 < μ)
    {d : ℕ} (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (α.length : ℝ))
    (hJ : ∀ᵐ z ∂m, μ ≤ q.J (X z)) (hL : 0 ≤ L) (hV : ∀ᵐ z ∂m, ‖q.V (X z)‖ ≤ L)
    (iw : Integrable (fun z => q.J (X z) * ‖w e y α q r (X z)‖ ^ 2) m)
    (ik : Integrable (fun z => q.J (X z) * ‖k e y α q r (X z)‖ ^ 2) m)
    (iY : Integrable (fun z => q.J (X z) * ‖Y e y α q r (X z)‖ ^ 2) m)
    (hU : weight μ (s₀ d) t (shift t y α) * size m (q.J ∘ X)
      (mixed (directional e) (shift t y α) (q.state - r.state) ∘ X) ≤ F)
    (hΦ : weight μ (s₀ d) t (shift t y α) * size m (q.J ∘ X)
      (mixed (directional e) (shift t y α) (q.speed - r.speed) ∘ X) ≤ F)
    {Z : Ω → ℝ} (mz : AEMeasurable Z m) (my : AEMeasurable (Y e y α q r ∘ X) m)
    (iz : Integrable (fun z => q.J (X z) * Z z ^ 2) m)
    (hz : (∫ z, q.J (X z) * Z z ^ 2 ∂m) ≤ F ^ 2) :
    Integrable (fun z => Z z * (weight μ (s₀ d) t α * Y e y α q r (X z))) m ∧
    (∫ z, |Z z * (weight μ (s₀ d) t α * Y e y α q r (X z))| ∂m) ≤
      μ ^ (-7/10 : ℝ) * (2 * (F + L * F)) ^ 2 := by
  have hj := hJ.mono fun _ hh => hμ.le.trans hh
  have hy' := (Y_gain X hq hr ht hy hμ hd hN hj hL hV iw ik iY hU hΦ).2.2
  have hy₂ := gain_square (J := q.J ∘ X) (f := Y e y α q r ∘ X) hj
    (weight_pos hμ (s₀ d) t α).le hμ hy'
  have hz' := hz.trans (show F ^ 2 ≤ (2 * (F + L * F)) ^ 2 by
    linarith only [sq_nonneg F, sq_nonneg (L * F), mul_nonneg hL (sq_nonneg F)])
  have iy : Integrable (fun z => q.J (X z) * (weight μ (s₀ d) t α * Y e y α q r (X z))^2) m := by
    convert iY.const_mul (weight μ (s₀ d) t α ^ 2) using 1
    funext z
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  exact Mixed.sharp_mixed (J := q.J ∘ X)
    (Y := fun z => weight μ (s₀ d) t α * Y e y α q r (X z)) hμ hJ mz
    ((aemeasurable_const (b := weight μ (s₀ d) t α)).mul my) iz iy hz' hy₂

end Gain

section Low

open Column

variable {Ω κ A : Type*} [MeasurableSpace Ω] [Fintype κ]
variable [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {m : Measure Ω} {J : Ω → ℝ} {H : ℝ}

omit [NormedSpace ℝ A] in
/-- Two estimates on Z are available. At length N - 1 the argument below
uses the bound at length N, without requiring a derivative of a corrected
transverse column. -/
theorem next_Z {N : ℕ} (hn : α.length < N) (y : ι) (Z : List ι → Ω → A)
    (low : ∀ β : List ι, β.length < N → weight μ s t β * size m J (Z β) ≤ H)
    (top : ∀ β : List ι, β.length = N → weight μ s t β * size m J (Z β) ≤ H) :
    weight μ s t (y :: α) * size m J (Z (y :: α)) ≤ H := by
  have he : (y :: α).length ≤ N := hn
  rcases he.eq_or_lt with h | h
  · exact top _ h
  · exact low _ h

/-- Section 10. The input u is the data at α and du is the data at
y :: α. The curve realizes these data as a value and a transverse derivative.
Differentiating Z gives the next Z plus the derivatives of the coefficients.
H is a common bound on the next Z and on the coefficient error T, each
with its own weight. -/
theorem transverse_loss (hy : y ≠ t) (α : List ι) (hμ : 0 < μ) (h1 : μ ≤ 1)
    {c : Ω → Coeff κ A} {u du : Ω → Data κ A} {δ : Ω → Change κ A} {b : Ω → Curve κ A}
    (hb : ∀ z, (b z).Realizes (c z) (u z) (du z) (δ z))
    (hJ : ∀ᵐ z ∂m, 0 ≤ J z)
    (iz : Integrable (fun z => J z * ‖(c z).Z (du z)‖ ^ 2) m)
    (it : Integrable (fun z => J z * ‖(c z).T (u z) (δ z)‖ ^ 2) m)
    (idZ : Integrable (fun z => J z * ‖deriv (b z).Z 0‖ ^ 2) m)
    (hZ : weight μ s t (y :: α) * size m J (fun z => (c z).Z (du z)) ≤ H)
    (hT : weight μ s t α * size m J (fun z => (c z).T (u z) (δ z)) ≤ H) :
    weight μ s t α * size m J (fun z => deriv (b z).Z 0) ≤
      4 * μ ^ (-9/10 : ℝ) * H := by
  have hp : ∀ᵐ z ∂m, ‖deriv (b z).Z 0‖ ≤
      ‖(c z).Z (du z)‖ + 1 * ‖(c z).T (u z) (δ z)‖ := by
    apply Filter.Eventually.of_forall
    intro z
    rw [(hb z).derivZ.deriv, Coeff.dZ_restore, one_mul]
    exact norm_add_le _ _
  have h := two_terms (J := J) (f := fun z => deriv (b z).Z 0)
    (g := fun z => (c z).Z (du z)) (u := fun z => (c z).T (u z) (δ z))
    hJ zero_le_one hp iz it idZ
  have he : 1 ≤ μ ^ (-9/10 : ℝ) := by
    calc
      1 = μ ^ (0 : ℝ) := (Real.rpow_zero _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hμ h1 (by norm_num)
  have hz := mul_le_mul_of_nonneg_right (weight_step hy hμ h1 s α)
    (show 0 ≤ size m J (fun z => (c z).Z (du z)) from Real.sqrt_nonneg _)
  have hpos := (weight_pos hμ s t α).le
  have hH := (mul_nonneg hpos (show 0 ≤ size m J (fun z => (c z).T (u z) (δ z))
    from Real.sqrt_nonneg _)).trans hT
  linarith only [mul_le_mul_of_nonneg_left h hpos, hz, hT,
    mul_le_mul_of_nonneg_left hZ (zero_le_one.trans he), mul_le_mul_of_nonneg_right he hH]

/-- Use the actual family of commuted data up to N. This form requires
no bounds on Z at orders above N, even when α has length N - 1. -/
theorem below_top {N : ℕ} (hn : α.length < N) (hy : y ≠ t) (hμ : 0 < μ) (h1 : μ ≤ 1)
    {c : Ω → Coeff κ A} (u : List ι → Ω → Data κ A)
    {δ : Ω → Change κ A} {b : Ω → Curve κ A}
    (hb : ∀ z, (b z).Realizes (c z) (u α z) (u (y :: α) z) (δ z))
    (hJ : ∀ᵐ z ∂m, 0 ≤ J z)
    (iz : Integrable (fun z => J z * ‖(c z).Z (u (y :: α) z)‖ ^ 2) m)
    (it : Integrable (fun z => J z * ‖(c z).T (u α z) (δ z)‖ ^ 2) m)
    (idZ : Integrable (fun z => J z * ‖deriv (b z).Z 0‖ ^ 2) m)
    (low : ∀ β : List ι, β.length < N →
      weight μ s t β * size m J (fun z => (c z).Z (u β z)) ≤ H)
    (top : ∀ β : List ι, β.length = N →
      weight μ s t β * size m J (fun z => (c z).Z (u β z)) ≤ H)
    (hT : weight μ s t α * size m J (fun z => (c z).T (u α z) (δ z)) ≤ H) :
    weight μ s t α * size m J (fun z => deriv (b z).Z 0) ≤
      4 * μ ^ (-9/10 : ℝ) * H :=
  transverse_loss hy α hμ h1 hb hJ iz it idZ
    (next_Z hn y (fun β z => (c z).Z (u β z)) low top) hT

end Low

end
end Cusp.Exchange
