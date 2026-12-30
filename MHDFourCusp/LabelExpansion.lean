import MHDFourCusp.LocalizationContact

/-!
# Derivative expansions near the terminal label

The coefficient β is computed by expanding the derivative of the spacing.
Its error is quadratic in ε because the first derivative of the leading
compression vanishes at the minimizing label. We also give a uniform
two-sided estimate for the curvature of the spacing on a fixed interval.
-/

set_option autoImplicit false
namespace MHDFourCusp.Localization
open Set Filter Topology
open scoped ContDiff
noncomputable section

/-- The mean value estimate applied after subtracting the tangent line. -/
theorem Uniform.taylor {f : ℝ → ℝ} {S : Set ℝ} {K x y : ℝ}
    (h : Uniform (deriv f) S K) (hf : Differentiable ℝ f) (hv : Convex ℝ S)
    (hx : x ∈ S) (hy : y ∈ S) :
    |f x - f y - deriv f y * (x-y)| ≤ K * (x-y)^2 := by
  let g := fun t => f t - f y - deriv f y * (t-y)
  have hg (t : ℝ) : HasDerivAt g (deriv f t - deriv f y) t := by
    simpa only [mul_one, g] using (((hf t).hasDerivAt.sub_const (f y)).sub
      (((hasDerivAt_id' t).sub_const y).const_mul (deriv f y)))
  have hK := (abs_nonneg _).trans (h.size _ hy)
  have hb (t : ℝ) (ht : t ∈ uIcc y x) : ‖deriv g t‖ ≤ K*|x-y| := by
    rw [(hg t).deriv, Real.norm_eq_abs]
    refine (h.diff t (hv.ordConnected.uIcc_subset hy hx ht) y hy).trans
      (mul_le_mul_of_nonneg_left ?_ hK)
    rcases le_total y x with hxy | hxy
    · rw [uIcc_of_le hxy] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact sub_le_sub_right ht.2 _
    · rw [uIcc_of_ge hxy] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr hxy)]
      exact neg_le_neg (sub_le_sub_right ht.1 _)
  have he := (convex_uIcc (𝕜 := ℝ) y x).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hg t).differentiableAt) hb left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs, g, mul_assoc, ← sq, sq_abs] using he

namespace Profile

def curvature (d : Profile) := d.τ * deriv (deriv d.P) d.a₀
def β (d : Profile) := -(deriv d.B d.a₀ + d.τ * deriv d.Q d.a₀) / d.curvature

theorem curvature_pos (d : Profile) : 0 < d.curvature :=
  mul_pos d.minimum.time_pos d.minimum.curvature

theorem beta_eq (d : Profile) :
    d.β * d.curvature = -(deriv d.B d.a₀ + d.τ * deriv d.Q d.a₀) :=
  div_mul_cancel₀ _ d.curvature_pos.ne'

/-- These remainders are the label derivatives of the spacing expansion.
The time derivative has a separate expansion with one extra power of ε. -/
def First (d : Profile) (D ε t a H : ℝ) : Prop :=
  |H - (ε*t*deriv d.P a + ε*deriv d.B a + ε^2*t*deriv d.Q a)| ≤ D*ε^2

def Second (d : Profile) (D ε t a H : ℝ) : Prop :=
  |H - (ε*t*deriv (deriv d.P) a + ε*deriv (deriv d.B) a +
    ε^2*t*deriv (deriv d.Q) a)| ≤ D*ε^2

def TimeRate (d : Profile) (D ε a H : ℝ) : Prop :=
  |H - (ε*d.P a + ε^2*d.Q a)| ≤ D*ε^3

/-- One can use any compact interval containing the critical label. -/
structure DerivativeControl (d : Profile) (S : Set ℝ) (K : ℝ) : Prop where
  convex : Convex ℝ S
  center : d.a₀ ∈ S
  bound : 0 < K
  P : Uniform d.P S K
  P' : Uniform (deriv d.P) S K
  P'' : Uniform (deriv (deriv d.P)) S K
  B' : Uniform (deriv d.B) S K
  Q' : Uniform (deriv d.Q) S K
  Q : Uniform d.Q S K
  B'' : ∀ a ∈ S, |deriv (deriv d.B) a| ≤ K
  Q'' : ∀ a ∈ S, |deriv (deriv d.Q) a| ≤ K

variable {d : Profile} {S : Set ℝ} {K D ε t a H δ C r : ℝ}

theorem derivative_control (d : Profile) (hS : IsCompact S) (hv : Convex ℝ S) (ha : d.a₀ ∈ S)
    (hB : ContDiff ℝ 2 d.B) (hQ : ContDiff ℝ 2 d.Q) :
    ∃ K, d.DerivativeControl S K := by
  have hp := (contDiff_infty_iff_deriv.mp d.minimum.smooth).2
  have hp' := (contDiff_infty_iff_deriv.mp hp).2
  have hb : ContDiff ℝ 1 (deriv d.B) :=
    (contDiff_succ_iff_deriv (n := 1) |>.mp (by simpa using hB : ContDiff ℝ (1+1) d.B)).2.2
  have hq : ContDiff ℝ 1 (deriv d.Q) :=
    (contDiff_succ_iff_deriv (n := 1) |>.mp (by simpa using hQ : ContDiff ℝ (1+1) d.Q)).2.2
  obtain ⟨k₀,h₀⟩ := d.control hS hv ha
  obtain ⟨k,h⟩ := h₀
  obtain ⟨k₁,h₁,hp₁⟩ := uniform (hp.of_le (by simp)) hS hv
  obtain ⟨k₂,h₂,hp₂⟩ := uniform (hp'.of_le (by simp)) hS hv
  obtain ⟨k₃,h₃,hb₁⟩ := uniform hb hS hv
  obtain ⟨k₄,h₄,hq₁⟩ := uniform hq hS hv
  obtain ⟨k₅,hb₂⟩ := hS.exists_bound_of_continuousOn (hb.continuous_deriv le_rfl).continuousOn
  obtain ⟨k₆,hq₂⟩ := hS.exists_bound_of_continuousOn (hq.continuous_deriv le_rfl).continuousOn
  have hk := h.bound
  have h₅ := le_abs_self k₅
  have h₆ := le_abs_self k₆
  have hp₅ := abs_nonneg k₅
  have hp₆ := abs_nonneg k₆
  refine ⟨k+k₁+k₂+k₃+k₄+|k₅|+|k₆|, hv, ha, by positivity,
    h.P.mono (by linarith), hp₁.mono (by linarith), hp₂.mono (by linarith),
    hb₁.mono (by linarith), hq₁.mono (by linarith), h.Q.mono (by linarith), ?_, ?_⟩
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hb₂ _ hx).trans (by linarith)
  · intro x hx
    rw [← Real.norm_eq_abs]
    exact (hq₂ _ hx).trans (by linarith)

theorem time_error (d : Profile) (he : 0 < ε) (ht : |t-d.time ε| ≤ δ) :
    |ε*t-d.τ| ≤ (|d.σ|+δ)*ε := by
  have ht' := d.scaled_time he (rfl : t-d.time ε = t-d.time ε)
  rw [ht', add_sub_cancel_left, abs_mul, abs_of_pos he, mul_comm]
  exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ht)) he.le

private theorem product {x y u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) :
    |x*y| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private theorem plus {x y u v : ℝ} (hx : |x| ≤ u) (hy : |y| ≤ v) :
    |x+y| ≤ u+v := (abs_add_le _ _).trans (add_le_add hx hy)

private theorem self {x : ℝ} (h : 0 ≤ x) : |x| ≤ x := (abs_of_nonneg h).le

def firstCost (d : Profile) (K D δ C : ℝ) :=
  D + d.τ*K*C^2 + (|d.σ|+δ)*K*C + K*C + d.τ*K*C + (|d.σ|+δ)*K

/-- Estimate the residual in the linearized equation for the critical
label. The factor P'(a) multiplying εt−τ is itself of order ε. -/
theorem DerivativeControl.first (h : d.DerivativeControl S K) (ha : a ∈ S)
    (he : 0 < ε) (ht : |t-d.time ε| ≤ δ) (hc : |a-d.a₀| ≤ C*ε)
    (h₁ : d.First D ε t a H) :
    |H - (d.curvature*(a-d.a₀) + ε*(deriv d.B d.a₀ + d.τ*deriv d.Q d.a₀))| ≤
      d.firstCost K D δ C * ε^2 := by
  have ht' := d.time_error he ht
  have hK := h.bound
  have hd := (h.P'.diff _ ha _ h.center).trans (mul_le_mul_of_nonneg_left hc hK.le)
  rw [d.minimum.critical, sub_zero] at hd
  have hp := h.P''.taylor
    (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp d.minimum.smooth).2).1 h.convex
    ha h.center
  rw [d.minimum.critical, sub_zero] at hp
  have hs : (a - d.a₀)^2 ≤ (C*ε)^2 := sq_le_sq.mpr (hc.trans (le_abs_self _))
  have h₂ := product (self d.minimum.time_pos.le) (hp.trans (mul_le_mul_of_nonneg_left hs hK.le))
  have h₃ := product ht' hd
  have h₄ := product (self he.le) ((h.B'.diff _ ha _ h.center).trans
    (mul_le_mul_of_nonneg_left hc hK.le))
  have h₅ := product (self (mul_pos he d.minimum.time_pos).le) ((h.Q'.diff _ ha _ h.center).trans
    (mul_le_mul_of_nonneg_left hc hK.le))
  have h₆ := product (self he.le) (product ht' (h.Q'.size _ ha))
  unfold First at h₁
  have hsum := plus (plus (plus (plus (plus h₁ h₂) h₃) h₄) h₅) h₆
  unfold firstCost curvature
  convert hsum using 1
  · congr 1
    ring
  · ring

theorem DerivativeControl.label_shift (h : d.DerivativeControl S K) (ha : a ∈ S)
    (he : 0 < ε) (ht : |t-d.time ε| ≤ δ) (hc : |a-d.a₀| ≤ C*ε)
    (h₁ : d.First D ε t a 0) :
    |a - (d.a₀ + ε * d.β)| ≤ d.firstCost K D δ C / d.curvature * ε^2 := by
  have hs := h.first ha he ht hc h₁
  rw [zero_sub, abs_neg] at hs
  rw [div_mul_eq_mul_div, le_div_iff₀ d.curvature_pos]
  have heq : (a - (d.a₀ + ε * d.β)) * d.curvature =
      d.curvature*(a-d.a₀) + ε*(deriv d.B d.a₀ + d.τ*deriv d.Q d.a₀) := by
    linear_combination -ε * d.beta_eq
  rwa [← abs_of_pos d.curvature_pos, ← abs_mul, heq]

def secondCost (d : Profile) (K D δ : ℝ) :=
  D + (|d.σ|+δ)*K + K + (d.τ+(|d.σ|+δ))*K

/-- Uniform curvature comparison before localizing the terminal label. -/
theorem DerivativeControl.second (h : d.DerivativeControl S K) (ha : a ∈ S)
    (hD : 0 ≤ D) (he : 0 < ε) (hs : ε ≤ 1) (ht : |t-d.time ε| ≤ δ)
    (h₂ : d.Second D ε t a H) :
    |H - d.τ * deriv (deriv d.P) a| ≤ d.secondCost K D δ * ε := by
  have hd := (abs_nonneg _).trans ht
  have ht' := d.time_error he ht
  have hv : |ε*t| ≤ d.τ + (|d.σ|+δ) := by
    have hh := plus (self d.minimum.time_pos.le)
      (ht'.trans (mul_le_of_le_one_right (by positivity) hs))
    rwa [add_sub_cancel] at hh
  have hx : ε^2 ≤ ε := by simpa [sq] using mul_le_of_le_one_right he.le hs
  have h₁ := product ht' (h.P''.size _ ha)
  have h₃ := product (self he.le) (h.B'' _ ha)
  have h₄ := product (self he.le) (product hv (h.Q'' _ ha))
  unfold Second at h₂
  have hsum := plus (plus (plus (h₂.trans (mul_le_mul_of_nonneg_left hx hD)) h₁) h₃) h₄
  unfold secondCost
  convert hsum using 1
  · congr 1
    ring
  · ring

theorem DerivativeControl.curvature_error (h : d.DerivativeControl S K) (ha : a ∈ S)
    (hD : 0 ≤ D) (he : 0 < ε) (hs : ε ≤ 1) (ht : |t-d.time ε| ≤ δ)
    (hc : |a-d.a₀| ≤ C*ε) (h₂ : d.Second D ε t a H) :
    |H - d.curvature| ≤ (d.secondCost K D δ + d.τ*K*C) * ε := by
  have h₁ := h.second ha hD he hs ht h₂
  have h₃ := product (self d.minimum.time_pos.le)
    ((h.P''.diff _ ha _ h.center).trans (mul_le_mul_of_nonneg_left hc h.bound.le))
  unfold curvature
  convert plus h₁ h₃ using 1
  · congr 1
    ring
  · ring

theorem DerivativeControl.rate (h : d.DerivativeControl S K) (ha : a ∈ S)
    (hD : 0 ≤ D) (he : 0 < ε) (hs : ε ≤ 1) (hₜ : d.TimeRate D ε a H) :
    |H - ε*d.P a| ≤ (D+K)*ε^2 := by
  have hp : ε^3 ≤ ε^2 := pow_le_pow_of_le_one he.le hs (by decide)
  unfold TimeRate at hₜ
  have hh := plus (hₜ.trans (mul_le_mul_of_nonneg_left hp hD))
    (product (self (sq_nonneg ε)) (h.Q.size _ ha))
  convert hh using 1
  · congr 1
    ring
  · ring

theorem DerivativeControl.time_error (h : d.DerivativeControl S K) (ha : a ∈ S)
    (hD : 0 ≤ D) (he : 0 < ε) (hs : ε ≤ 1) (hc : |a-d.a₀| ≤ C*ε)
    (hₜ : d.TimeRate D ε a H) :
    |H + ε*d.k| ≤ (D+K+K*C)*ε^2 := by
  have h₁ := h.rate ha hD he hs hₜ
  have h₂ := product (self he.le)
    ((h.P.diff _ ha _ h.center).trans (mul_le_mul_of_nonneg_left hc h.bound.le))
  unfold k
  convert plus h₁ h₂ using 1
  · congr 1
    ring
  · ring

/-- The first-order amplitude coefficient is h' = P/g at the rest state. -/
def Wave (d : Profile) (g D ε a v : ℝ) : Prop := |v - ε * (d.P a / g)| ≤ D*ε^2

theorem wave_fromData {u : MHD.State} {φ : ℝ → MHD.State} {labels times : Family → ℝ}
    (h : MHD.InitialTest u φ labels times) (i : Family) {B Q : ℝ → ℝ}
    (hB : ContDiff ℝ 1 B) (hQ : ContDiff ℝ 1 Q) (x : ℝ) :
    (fromData h i hB hQ).P x / MHD.genuine i u =
      deriv (fun a => MHD.magnetosonicRow i u (φ a)) x :=
  mul_div_cancel_left₀ _ (MHD.genuine_ne i h.domain)

theorem DerivativeControl.wave_error (h : d.DerivativeControl S K) (ha : a ∈ S)
    (he : 0 < ε) (hc : |a-d.a₀| ≤ C*ε) {v g : ℝ} (hg : g ≠ 0) (hᵥ : d.Wave g D ε a v) :
    |v - ε * (d.P d.a₀ / g)| ≤ (D + K*C/|g|) * ε^2 := by
  have h₁ := (h.P.diff _ ha _ h.center).trans (mul_le_mul_of_nonneg_left hc h.bound.le)
  have h₂ : |d.P a / g - d.P d.a₀ / g| ≤ K*(C*ε)/|g| := by
    rw [← sub_div, abs_div]
    exact div_le_div_of_nonneg_right h₁ (abs_pos.mpr hg).le
  unfold Wave at hᵥ
  convert plus hᵥ (product (self he.le) h₂) using 1
  · congr 1
    ring
  · ring

def Narrow (d : Profile) (K r : ℝ) : Prop :=
  K*r ≤ d.k/4 ∧ d.τ*K*r ≤ d.curvature/4

theorem narrow (d : Profile) (hK : 0 < K) : ∃ r₀ : ℝ, 0 < r₀ ∧
    ∀ r, r ≤ r₀ → d.Narrow K r := by
  obtain ⟨r₁,hr₁,h₁⟩ := exists_pos_mul_lt (div_pos d.k_pos (show (0:ℝ)<4 by norm_num)) K
  obtain ⟨r₂,hr₂,h₂⟩ := exists_pos_mul_lt (div_pos d.curvature_pos
    (show (0:ℝ)<4 by norm_num)) (d.τ*K)
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun r hr => ⟨?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_left (hr.trans (min_le_left _ _)) hK.le).trans h₁.le
  · exact (mul_le_mul_of_nonneg_left (hr.trans (min_le_right _ _))
      (mul_pos d.minimum.time_pos hK).le).trans h₂.le

/-- On one fixed interval of labels the two strict inequalities persist
on the whole short time window. This interval is chosen before ε. -/
theorem DerivativeControl.signs (h : d.DerivativeControl S K) (hD : 0 ≤ D)
    (hδ : 0 < δ) (hr : d.Narrow K r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ S, |a-d.a₀| ≤ r →
      (∀ t H, |t-d.time ε| ≤ δ → d.Second D ε t a H →
        d.curvature/2 ≤ H ∧ H ≤ 3*d.curvature/2) ∧
      (∀ H, d.TimeRate D ε a H → ε*d.k/2 ≤ -H ∧ -H ≤ 3*ε*d.k/2) := by
  have hK := h.bound
  have ht := d.minimum.time_pos
  have hc : 0 ≤ d.secondCost K D δ := by unfold secondCost; positivity
  obtain ⟨α,hα,h₁⟩ := exists_pos_mul_lt (div_pos d.curvature_pos (show (0:ℝ)<4 by norm_num))
    (d.secondCost K D δ)
  obtain ⟨β,hβ,h₂⟩ := exists_pos_mul_lt (div_pos d.k_pos (show (0:ℝ)<4 by norm_num)) (D+K)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hα).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds hβ).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds one_pos).filter_mono nhdsWithin_le_nhds] with ε he ha hb hs
  change 0 < ε at he
  intro a has har
  constructor
  · intro t H htime hH
    have hh := (h.second has hD he hs.le htime hH).trans
      ((mul_le_mul_of_nonneg_left ha.le hc).trans h₁.le)
    have hl := product (self ht.le) ((h.P''.diff _ has _ h.center).trans
      (mul_le_mul_of_nonneg_left har hK.le))
    have hl' : |d.τ * deriv (deriv d.P) a - d.curvature| ≤ d.curvature/4 := by
      rw [curvature, ← mul_sub]
      exact hl.trans (by rw [← mul_assoc]; exact hr.2)
    constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
      (abs_le.mp hl').1, (abs_le.mp hl').2]
  · intro H hH
    have ht' := h.rate has hD he hs.le hH
    have hh := (mul_le_mul_of_nonneg_left hb.le (show 0 ≤ D+K by positivity)).trans h₂.le
    have hl := (h.P.diff _ has _ h.center).trans ((mul_le_mul_of_nonneg_left har hK.le).trans hr.1)
    have hl' : |H + ε*d.k| ≤ ε*d.k/2 := by
      have hg := plus ht' (product (self he.le) hl)
      rw [show H - ε*d.P a + ε*(d.P a - d.P d.a₀) = H + ε*d.k by unfold k; ring] at hg
      exact hg.trans (by linarith only [mul_le_mul_of_nonneg_left hh he.le])
    constructor <;> linarith only [(abs_le.mp hl').1, (abs_le.mp hl').2]

end Profile
end
end MHDFourCusp.Localization
