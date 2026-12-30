import MHDFourCusp.InitialTest
import Mathlib.Analysis.Calculus.Taylor

/-!
# Localizing the first zero of the spacing

Section 3, `ip:timing`, `ip:local`, `ip:lower` and `ip:coarse`.
We treat one family. All constants are independent of the available
regular subgraph and of the point on it. The input from the evolution
is the pair of pointwise remainders in `ip:asympt`.
-/

set_option autoImplicit false

namespace MHDFourCusp.Localization

open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- A strictly negative nondegenerate global minimum of the compression. -/
structure Minimum (P : ℝ → ℝ) (a₀ τ : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ P
  negative : P a₀ < 0
  strict : ∀ a, a ≠ a₀ → P a₀ < P a
  critical : deriv P a₀ = 0
  curvature : 0 < deriv (deriv P) a₀
  time : τ = 1 / (-P a₀)

variable {P : ℝ → ℝ} {a₀ τ : ℝ}

theorem Minimum.time_pos (h : Minimum P a₀ τ) : 0 < τ :=
  h.time.symm ▸ one_div_pos.mpr (neg_pos.mpr h.negative)

theorem Minimum.normalized (h : Minimum P a₀ τ) : τ * P a₀ = -1 := by
  rw [h.time, div_neg, neg_mul, one_div, inv_mul_cancel₀ h.negative.ne]

/-- Taylor's estimate is used only on a neighbourhood of the minimizing
label. Away from it strict minimality and compactness suffice. -/
theorem Minimum.near (h : Minimum P a₀ τ) :
    ∀ᶠ a in 𝓝 a₀, deriv (deriv P) a₀ / 4 * (a-a₀)^2 ≤ P a - P a₀ := by
  have hp : ContDiffOn ℝ ((2 : ℕ) : WithTop ℕ∞) P univ :=
    (h.smooth.of_le (by decide)).contDiffOn
  have hT := (taylor_isLittleO (n := 2) convex_univ (mem_univ a₀) hp).bound
    (div_pos h.curvature (by norm_num : (0:ℝ) < 4))
  rw [nhdsWithin_univ] at hT
  filter_upwards [hT] with a ha
  have he : taylorWithinEval P 2 univ a₀ a =
      P a₀ + (a-a₀)^2 * deriv (deriv P) a₀ / 2 := by
    rw [taylorWithinEval_succ P 1, taylorWithinEval_succ P 0, taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ, iteratedDeriv_succ, iteratedDeriv_zero,
      h.critical, smul_eq_mul]
    norm_num
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, he, abs_of_nonneg (sq_nonneg (a-a₀))] at ha
  linarith only [(abs_le.mp ha).1]

theorem Minimum.quadratic (h : Minimum P a₀ τ) {S : Set ℝ} (hS : IsCompact S) :
    ∃ η : ℝ, 0 < η ∧ ∀ a ∈ S, η * |a-a₀|^2 ≤ 1 + τ * P a := by
  obtain ⟨V,hV,hopen,h₀⟩ := mem_nhds_iff.mp h.near
  have hlocal : 0 < deriv (deriv P) a₀ / 4 := div_pos h.curvature (by norm_num)
  have hfar : ∃ d : ℝ, 0 < d ∧ ∀ a ∈ S \ V, d * (a-a₀)^2 ≤ P a - P a₀ := by
    rcases (S \ V).eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, by simp [hempty]⟩
    let F (a : ℝ) := (P a - P a₀) / (a-a₀)^2
    have hn (a : ℝ) (ha : a ∈ S \ V) : a ≠ a₀ := fun e => ha.2 (e.symm ▸ h₀)
    have hs (a : ℝ) (ha : a ∈ S \ V) : 0 < (a-a₀)^2 :=
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hn a ha))
    have hc : ContinuousOn F (S \ V) :=
      (h.smooth.continuous.continuousOn.sub continuousOn_const).div
        ((continuousOn_id.sub continuousOn_const).pow 2) (fun a ha => (hs a ha).ne')
    obtain ⟨x,hx,hm⟩ := (hS.diff hopen).exists_isMinOn hne hc
    exact ⟨F x, div_pos (sub_pos.mpr (h.strict x (hn x hx))) (hs x hx),
      fun a ha => (le_div_iff₀ (hs a ha)).mp (hm ha)⟩
  obtain ⟨d,hd,hbound⟩ := hfar
  let r := min d (deriv (deriv P) a₀ / 4)
  refine ⟨τ*r, mul_pos h.time_pos (lt_min hd hlocal), fun a ha => ?_⟩
  have ht : r * (a-a₀)^2 ≤ P a - P a₀ := by
    by_cases hv : a ∈ V
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans (hV hv)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans
        (hbound a ⟨ha,hv⟩)
  rw [sq_abs, mul_assoc]
  refine (mul_le_mul_of_nonneg_left ht h.time_pos.le).trans ?_
  rw [mul_sub, h.normalized]
  linarith

/-- The actual MHD initial test supplies all the hypotheses on P. -/
theorem of_initial_test {u : MHD.State} {φ : ℝ → MHD.State} {a τ : Family → ℝ}
    (h : MHD.InitialTest u φ a τ) (i : Family) :
    Minimum (MHD.compression u φ i) (a i) (τ i) := by
  have hp := (MHD.magnetosonicRow i u).contDiff.comp h.profile.1
  exact ⟨contDiff_const.mul (contDiff_infty_iff_deriv.mp hp).2, h.negative i, h.strict i,
    h.critical i, h.curvature i, h.time i⟩

/-- The coefficient V is the product of the rest-state genuine
nonlinearity coefficient and the projected initial profile. -/
structure Profile where
  P : ℝ → ℝ
  B : ℝ → ℝ
  Q : ℝ → ℝ
  V : ℝ → ℝ
  a₀ : ℝ
  τ : ℝ
  c : ℝ
  minimum : Minimum P a₀ τ
  smoothB : ContDiff ℝ 1 B
  smoothQ : ContDiff ℝ 1 Q
  smoothV : ContDiff ℝ 1 V

def fromData {u : MHD.State} {φ : ℝ → MHD.State} {a τ : Family → ℝ}
    (h : MHD.InitialTest u φ a τ) (i : Family) {B Q : ℝ → ℝ}
    (hB : ContDiff ℝ 1 B) (hQ : ContDiff ℝ 1 Q) : Profile where
  P := MHD.compression u φ i
  B := B
  Q := Q
  V := fun x => MHD.genuine i u * MHD.magnetosonicRow i u (φ x)
  a₀ := a i
  τ := τ i
  c := MHD.eigenvalue i u
  minimum := of_initial_test h i
  smoothB := hB
  smoothQ := hQ
  smoothV := contDiff_const.mul
    (((MHD.magnetosonicRow i u).contDiff.comp h.profile.1).of_le (by simp))

/-- A common bound for values and differences on a compact interval. -/
structure Uniform (f : ℝ → ℝ) (S : Set ℝ) (K : ℝ) : Prop where
  size : ∀ a ∈ S, |f a| ≤ K
  diff : ∀ a ∈ S, ∀ b ∈ S, |f a - f b| ≤ K * |a-b|

theorem Uniform.mono {f : ℝ → ℝ} {S : Set ℝ} {K L : ℝ} (h : Uniform f S K)
    (hKL : K ≤ L) : Uniform f S L :=
  ⟨fun a ha => (h.size a ha).trans hKL,
    fun a ha b hb => (h.diff a ha b hb).trans (mul_le_mul_of_nonneg_right hKL (abs_nonneg _))⟩

theorem uniform {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {S : Set ℝ}
    (hc : IsCompact S) (hv : Convex ℝ S) : ∃ K : ℝ, 0 < K ∧ Uniform f S K := by
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hf.continuous_deriv le_rfl).continuousOn
  let K := max 1 (max A B)
  have h₁ : A ≤ K := (le_max_left A B).trans (le_max_right _ _)
  have h₂ : B ≤ K := (le_max_right A B).trans (le_max_right _ _)
  refine ⟨K, one_pos.trans_le (le_max_left _ _), ?_, ?_⟩
  · intro a ha
    rw [← Real.norm_eq_abs]
    exact (hA a ha).trans h₁
  · intro a ha b hb
    simp only [← Real.norm_eq_abs]
    exact hv.norm_image_sub_le_of_norm_deriv_le (fun x _ => hf.differentiable le_rfl x)
      (fun x hx => (hB x hx).trans h₂) hb ha

namespace Profile

def k (d : Profile) := -d.P d.a₀
def σ (d : Profile) := d.τ * d.B d.a₀ + d.τ^2 * d.Q d.a₀
def ξ (d : Profile) := d.a₀ + d.τ * d.V d.a₀
def time (d : Profile) (ε : ℝ) := d.τ/ε + d.σ
def position (d : Profile) (ε : ℝ) := d.c * d.time ε + d.ξ
def H (d : Profile) (a Δ : ℝ) := (d.σ + Δ) * d.P a + d.B a + d.τ * d.Q a

/-- Pointwise input from the fourth line of `ip:asympt`. -/
def Spacing (d : Profile) (D ε t a J : ℝ) : Prop :=
  |J - (1 + ε*t*d.P a + ε*d.B a + ε^2*t*d.Q a)| ≤ D*ε^2

/-- Pointwise input from the fifth line of `ip:asympt`. -/
def Position (d : Profile) (D ε t a X : ℝ) : Prop :=
  |X - (a + d.c*t + ε*t*d.V a)| ≤ D*ε

/-- These constants use the profile alone. -/
structure Control (d : Profile) (S : Set ℝ) (η K : ℝ) : Prop where
  center : d.a₀ ∈ S
  positive : 0 < η
  bound : 0 < K
  quadratic : ∀ a ∈ S, η*|a-d.a₀|^2 ≤ 1 + d.τ*d.P a
  P : Uniform d.P S K
  B : Uniform d.B S K
  Q : Uniform d.Q S K
  V : Uniform d.V S K

variable {d : Profile} {S : Set ℝ} {η K ε t a J X D C₀ L Δ δ : ℝ}

theorem control (d : Profile) (hc : IsCompact S) (hv : Convex ℝ S) (hm : d.a₀ ∈ S) :
    ∃ η K, d.Control S η K := by
  obtain ⟨η,hη,hq⟩ := d.minimum.quadratic hc
  obtain ⟨K₁,h₁,hP⟩ := uniform (d.minimum.smooth.of_le (by simp)) hc hv
  obtain ⟨K₂,h₂,hB⟩ := uniform d.smoothB hc hv
  obtain ⟨K₃,h₃,hQ⟩ := uniform d.smoothQ hc hv
  obtain ⟨K₄,h₄,hV⟩ := uniform d.smoothV hc hv
  exact ⟨η, K₁+K₂+K₃+K₄, hm, hη, by positivity, hq,
    hP.mono (by linarith), hB.mono (by linarith),
    hQ.mono (by linarith), hV.mono (by linarith)⟩

theorem k_pos (d : Profile) : 0 < d.k := neg_pos.mpr d.minimum.negative

theorem normalized (d : Profile) : d.τ * d.k = 1 := by
  rw [k, mul_neg, d.minimum.normalized, neg_neg]

theorem min_le (d : Profile) (a : ℝ) : -d.k ≤ d.P a := by
  rw [k, neg_neg]
  rcases eq_or_ne a d.a₀ with he | hn
  · rw [he]
  · exact (d.minimum.strict _ hn).le

theorem timing (d : Profile) : d.k * d.σ = d.B d.a₀ + d.τ * d.Q d.a₀ := by
  unfold σ
  linear_combination (d.B d.a₀ + d.τ * d.Q d.a₀) * d.normalized

theorem center_cancel (d : Profile) (Δ : ℝ) : d.H d.a₀ Δ = -d.k * Δ := by
  have h := d.timing
  unfold H
  unfold k at *
  linarith only [h]

theorem scaled_time (d : Profile) (hε : 0 < ε) (ht : Δ = t - d.time ε) :
    ε*t = d.τ + ε*(d.σ+Δ) := by
  rw [ht, time]
  field_simp
  ring

def localCost (d : Profile) (K D C₀ : ℝ) := D + (|d.σ| + C₀)*K
def variationCost (d : Profile) (K C₀ : ℝ) := (|d.σ| + C₀)*K + K + d.τ*K
def lowerCost (d : Profile) (η K D C₀ : ℝ) :=
  d.localCost K D C₀ + (d.variationCost K C₀)^2 / (2*η)
def positionCost (d : Profile) (K D C₀ : ℝ) := 1 + d.τ*K + d.localCost K D C₀
def coarseCost (K D L : ℝ) := K + L*K + D

theorem Control.local_nonneg (h : d.Control S η K) (hD : 0 ≤ D) (hC : 0 ≤ C₀) :
    0 ≤ d.localCost K D C₀ := by
  have hK := h.bound
  unfold localCost
  positivity

theorem Control.lower_nonneg (h : d.Control S η K) (hD : 0 ≤ D) (hC : 0 ≤ C₀) :
    0 ≤ d.lowerCost η K D C₀ :=
  add_nonneg (h.local_nonneg hD hC) (div_nonneg (sq_nonneg _) (mul_pos two_pos h.positive).le)

/-- The error after translating the time origin consists of the old remainder
and ε² times the product of Q with the translated bounded time. -/
theorem Control.local_spacing (h : d.Control S η K) (ha : a ∈ S)
    (hε : 0 < ε) (ht : Δ = t - d.time ε) (hΔ : |Δ| ≤ C₀)
    (hJ : d.Spacing D ε t a J) :
    |J - (1 + d.τ*d.P a + ε*d.H a Δ)| ≤ d.localCost K D C₀ * ε^2 := by
  have he : J - (1 + d.τ*d.P a + ε*d.H a Δ) =
      (J - (1 + ε*t*d.P a + ε*d.B a + ε^2*t*d.Q a)) + (d.σ+Δ)*d.Q a*ε^2 := by
    unfold H
    linear_combination (d.P a + ε*d.Q a) * d.scaled_time hε ht
  rw [he, localCost, add_mul D]
  refine (abs_add_le _ _).trans (add_le_add hJ ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl hΔ)) (h.Q.size a ha)
      (abs_nonneg _) (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hΔ))) (sq_nonneg _)

/-- In particular the corrected time cancels the order-ε residual at the
minimizer, uniformly for bounded translations. -/
theorem Control.center_spacing (h : d.Control S η K) (hε : 0 < ε)
    (ht : Δ = t - d.time ε) (hΔ : |Δ| ≤ C₀) (hJ : d.Spacing D ε t d.a₀ J) :
    |J + ε*d.k*Δ| ≤ d.localCost K D C₀ * ε^2 := by
  have he := h.local_spacing h.center hε ht hΔ hJ
  rw [d.minimum.normalized, d.center_cancel, add_neg_cancel, zero_add, neg_mul,
    mul_neg, sub_neg_eq_add, ← mul_assoc] at he
  exact he

theorem Control.H_diff (h : d.Control S η K) (ha : a ∈ S) (hΔ : |Δ| ≤ C₀) :
    |d.H a Δ - d.H d.a₀ Δ| ≤ d.variationCost K C₀ * |a - d.a₀| := by
  have he : d.H a Δ - d.H d.a₀ Δ = (d.σ+Δ)*(d.P a - d.P d.a₀) +
      (d.B a - d.B d.a₀) + d.τ*(d.Q a - d.Q d.a₀) := by unfold H; ring
  have hc := (abs_nonneg _).trans hΔ
  rw [he, variationCost, add_mul _ (d.τ*K), add_mul _ K, mul_assoc (|d.σ|+C₀), mul_assoc d.τ]
  refine (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ?_ (h.B.diff _ ha _ h.center))) ?_)
  · rw [abs_mul]
    exact mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl hΔ))
      (h.P.diff _ ha _ h.center) (abs_nonneg _) (by positivity)
  · rw [abs_mul, abs_of_pos d.minimum.time_pos]
    exact mul_le_mul_of_nonneg_left (h.Q.diff _ ha _ h.center) d.minimum.time_pos.le

theorem young {M r : ℝ} (hη : 0 < η) :
    ε * (M * r) ≤ η/2 * r^2 + M^2 / (2*η) * ε^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * η by positivity)
  have hz : (2*η)*(M^2 / (2*η)) = M^2 := mul_div_cancel₀ _ (by positivity)
  rw [mul_add, ← mul_assoc _ _ (ε^2), hz]
  linarith only [sq_nonneg (η*r - M*ε)]

/-- The lower bound `ip:lower` retains half the positive quadratic term.
No smallness relative to the distance to the minimizing label is required. -/
theorem Control.lower (h : d.Control S η K) (ha : a ∈ S)
    (hε : 0 < ε) (ht : Δ = t - d.time ε) (hΔ : |Δ| ≤ C₀)
    (hJ : d.Spacing D ε t a J) :
    η/2 * |a-d.a₀|^2 - ε*d.k*Δ - d.lowerCost η K D C₀ * ε^2 ≤ J := by
  have he := (abs_le.mp (h.local_spacing ha hε ht hΔ hJ)).1
  have hl := (abs_le.mp (h.H_diff ha hΔ)).1
  rw [d.center_cancel] at hl
  have hh := mul_le_mul_of_nonneg_left hl hε.le
  have hy := young (ε := ε) (M := d.variationCost K C₀) (r := |a-d.a₀|) h.positive
  unfold lowerCost
  linarith only [he, hh, hy, h.quadratic a ha]

theorem Control.local_position (h : d.Control S η K) (ha : a ∈ S)
    (hD : 0 ≤ D) (hε : 0 < ε) (ht : Δ = t - d.time ε) (hΔ : |Δ| ≤ C₀)
    (hX : d.Position D ε t a X) :
    |X - d.position ε - d.c*Δ| ≤ d.positionCost K D C₀ * (|a-d.a₀| + ε) := by
  have he : X - d.position ε - d.c*Δ =
      (X - (a + d.c*t + ε*t*d.V a)) + (a - d.a₀) +
        d.τ*(d.V a - d.V d.a₀) + (d.σ+Δ)*d.V a*ε := by
    unfold position ξ
    linear_combination d.V a * d.scaled_time hε ht - d.c * ht
  have hc := (abs_nonneg _).trans hΔ
  have hK := h.bound
  have hτ := d.minimum.time_pos
  have hv : |d.τ * (d.V a - d.V d.a₀)| ≤ d.τ * (K * |a-d.a₀|) := by
    rw [abs_mul, abs_of_pos hτ]
    exact mul_le_mul_of_nonneg_left (h.V.diff _ ha _ h.center) hτ.le
  have ht' : |(d.σ+Δ)*d.V a*ε| ≤ (|d.σ|+C₀)*K*ε := by
    rw [abs_mul, abs_of_pos hε, abs_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl hΔ)) (h.V.size a ha)
        (abs_nonneg _) (by positivity)) hε.le
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add hX (le_refl |a-d.a₀|))) hv)) ht').trans ?_)
  have hleft : 0 ≤ (1+d.τ*K)*ε := by positivity
  have hright := mul_nonneg (h.local_nonneg hD hc) (abs_nonneg (a-d.a₀))
  unfold positionCost localCost at *
  linarith only [hleft, hright]

/-- The estimate for the whole earlier range only uses the leading sign
and the upper bound for the scaled time. -/
theorem Control.coarse (h : d.Control S η K) (ha : a ∈ S) (hD : 0 ≤ D)
    (hε : 0 < ε) (he : ε ≤ 1) (ht : 0 ≤ t) (hL : ε*t ≤ L)
    (hJ : d.Spacing D ε t a J) :
    1 - ε*t*d.k - coarseCost K D L * ε ≤ J := by
  have hK := h.bound
  have hj := (abs_le.mp hJ).1
  have hp := mul_le_mul_of_nonneg_left (d.min_le a) (mul_nonneg hε.le ht)
  have hb := mul_le_mul_of_nonneg_left (abs_le.mp (h.B.size a ha)).1 hε.le
  have hq := mul_le_mul_of_nonneg_left (abs_le.mp (h.Q.size a ha)).1
    (show 0 ≤ ε^2*t by positivity)
  have hq' := mul_le_mul_of_nonneg_left hL (show 0 ≤ K*ε by positivity)
  have hr := mul_le_mul_of_nonneg_left he (show 0 ≤ D*ε by positivity)
  unfold coarseCost
  linarith only [hj, hp, hb, hq, hq', hr]

/-- For the whole strip the distance estimate uses no bound on Δ. -/
theorem Control.coarse_position (h : d.Control S η K) (ha : a ∈ S)
    (hD : 0 ≤ D) (hε : 0 < ε) (he : ε ≤ 1) (ht : 0 ≤ t) (hL : ε*t ≤ L)
    (hX : d.Position D ε t a X) :
    |X - d.position ε| ≤ |d.c| * |t - d.time ε| + (|a| + |d.ξ| + L*K + D) := by
  have hr : |X - (a + d.c*t + ε*t*d.V a)| ≤ D := hX.trans (mul_le_of_le_one_right hD he)
  have hv : |ε*t*d.V a| ≤ L*K := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg hε.le ht)]
    exact mul_le_mul hL (h.V.size _ ha) (abs_nonneg _) ((mul_nonneg hε.le ht).trans hL)
  rw [show X - d.position ε =
      d.c * (t-d.time ε) + (a - d.ξ + ε*t*d.V a + (X - (a + d.c*t + ε*t*d.V a)))
      by unfold position; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add le_rfl ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) hv)) hr))

/-- The far and near estimates are matched at this fixed time difference. -/
def window (d : Profile) (K D L : ℝ) :=
  max 1 (d.σ + (coarseCost K D L + 1) / d.k)

theorem window_pos (d : Profile) (K D L : ℝ) : 0 < d.window K D L :=
  one_pos.trans_le (le_max_left _ _)

theorem Control.far (h : d.Control S η K) (ha : a ∈ S)
    (hD : 0 ≤ D) (hε : 0 < ε) (he : ε ≤ 1) (ht : 0 ≤ t) (hL : ε*t ≤ L)
    (htime : t - d.time ε ≤ -d.window K D L) (hJ : d.Spacing D ε t a J) :
    ε ≤ J := by
  have h₁ : d.σ + (coarseCost K D L + 1) / d.k ≤ d.window K D L := le_max_right _ _
  have h₂ : (coarseCost K D L + 1) / d.k ≤ -(d.σ + (t - d.time ε)) := by
    linarith only [h₁, htime]
  have h₃ := mul_le_mul_of_nonneg_left ((div_le_iff₀ d.k_pos).mp h₂) hε.le
  have heq := d.scaled_time hε (rfl : t-d.time ε = t-d.time ε)
  refine le_trans ?_ (h.coarse ha hD hε he ht hL hJ)
  linarith only [h₃, congrArg (· * d.k) heq, d.normalized]

/-- Strict exclusion before the fixed margin δ, with a lower bound uniform
on every regular truncation. The size condition on ε comes after δ. -/
theorem Control.before (h : d.Control S η K) (hD : 0 ≤ D) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t a J, a ∈ S → 0 ≤ t → ε*t ≤ L →
      t ≤ d.time ε - δ → d.Spacing D ε t a J → min 1 (d.k*δ/2) * ε ≤ J := by
  let C₀ := d.window K D L
  let C := d.lowerCost η K D C₀
  have hC : 0 ≤ C := h.lower_nonneg hD (d.window_pos K D L).le
  obtain ⟨e,he,hsmall⟩ := exists_pos_mul_lt (half_pos (mul_pos d.k_pos hδ)) C
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds he).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with ε hε hε' hs
  change 0 < ε at hε
  intro t a J ha ht hL htime hJ
  by_cases hfar : t - d.time ε ≤ -C₀
  · refine le_trans ?_ (h.far ha hD hε hs.le ht hL hfar hJ)
    exact mul_le_of_le_one_left hε.le (min_le_left _ _)
  have hΔ : |t-d.time ε| ≤ C₀ := by
    rw [abs_le]
    have hpos : 0 < C₀ := d.window_pos K D L
    constructor <;> linarith
  have hnear := h.lower ha hε rfl hΔ hJ
  have hsm := (mul_le_mul_of_nonneg_left hε'.le hC).trans hsmall.le
  have hgap : δ ≤ -(t-d.time ε) := by linarith only [htime]
  have hshift := mul_le_mul_of_nonneg_left hgap (mul_pos hε d.k_pos).le
  have hq := mul_nonneg (half_pos h.positive).le (sq_nonneg |a-d.a₀|)
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le).trans ?_
  change C * ε ≤ _ at hsm
  dsimp only [C] at hsm
  linarith only [hnear, mul_le_mul_of_nonneg_right hsm hε.le, hshift, hq]

/-- Bounds on a fixed time window with the same constant at the center
and off it. The constant does not depend on the set of labels surviving
up to a given time. -/
theorem Control.local_bounds (h : d.Control S η K) (hD : 0 ≤ D)
    (hε : 0 < ε) (hΔ : |t - d.time ε| ≤ C₀) :
    (∀ a ∈ S, ∀ J, d.Spacing D ε t a J →
      η/2 * (a-d.a₀)^2 - ε*d.k*(t-d.time ε) - d.lowerCost η K D C₀ * ε^2 ≤ J) ∧
    (∀ J, d.Spacing D ε t d.a₀ J →
      J ≤ -ε*d.k*(t-d.time ε) + d.lowerCost η K D C₀ * ε^2) ∧
    (∀ a ∈ S, ∀ X, d.Position D ε t a X →
      |X-d.position ε-d.c*(t-d.time ε)| ≤ d.positionCost K D C₀ * (|a-d.a₀|+ε)) := by
  refine ⟨fun a ha J hj => ?_, fun J hj => ?_, fun a ha _ hx => h.local_position ha hD hε rfl hΔ hx⟩
  · simpa only [sq_abs] using h.lower ha hε rfl hΔ hj
  · have hc : d.localCost K D C₀ ≤ d.lowerCost η K D C₀ :=
      le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (mul_pos two_pos h.positive).le)
    have he := (abs_le.mp (h.center_spacing hε rfl hΔ hj)).2
    linarith only [he, mul_le_mul_of_nonneg_right hc (sq_nonneg ε)]

/-- The spacing expansion in `ip:asympt` excludes all earlier times by a
single positive bound once the margin to the predicted time is fixed. -/
theorem before (d : Profile) (hc : IsCompact S) (hv : Convex ℝ S) (hm : d.a₀ ∈ S)
    (hD : 0 ≤ D) (hδ : 0 < δ) (L : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ t a J, a ∈ S → 0 ≤ t → ε*t ≤ L →
      t ≤ d.time ε - δ → d.Spacing D ε t a J → min 1 (d.k*δ/2) * ε ≤ J := by
  obtain ⟨η,K,h⟩ := d.control hc hv hm
  exact h.before hD hδ L

end Profile
end
end MHDFourCusp.Localization
