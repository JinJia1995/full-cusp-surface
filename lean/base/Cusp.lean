import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cusp formation near plane simple waves in arbitrary space dimension

Formalization, first installment. The statements below cover the plane wave,
energy algebra, right-derivative comparison, and consequences of the regular
graph estimates. They do not assert the PDE estimates themselves.
See README.md for the correspondence with the English paper.
-/


/-! ## Plane -/

/-! Section 2. The first compression of a plane characteristic map. -/

namespace Cusp.Plane

noncomputable section

open Filter Set
open scoped Topology

/-- The speed derivative has a unique negative minimum at c. Its first
derivative there vanishes by Fermat's theorem. -/
structure Compression (w : ℝ → ℝ) (c : ℝ) : Prop where
  d₁ : Differentiable ℝ w
  d₂ : Differentiable ℝ (deriv w)
  d₃ : DifferentiableAt ℝ (deriv (deriv w)) c
  negative : deriv w c < 0
  strict : ∀ x, x ≠ c → deriv w c < deriv w x
  cubic : 0 < deriv (deriv (deriv w)) c

def X (w : ℝ → ℝ) (t x : ℝ) : ℝ := x + t * w x

def T (w : ℝ → ℝ) (c : ℝ) : ℝ := -1 / deriv w c

namespace Compression

variable {w : ℝ → ℝ} {c : ℝ} (h : Compression w c)

include h

theorem minimum (x : ℝ) : deriv w c ≤ deriv w x := by
  by_cases hx : x = c
  · exact le_of_eq (congrArg (deriv w) hx.symm)
  · exact (h.strict x hx).le

theorem stationary : deriv (deriv w) c = 0 := by
  have hm : IsLocalMin (deriv w) c := Eventually.of_forall h.minimum
  exact hm.deriv_eq_zero

theorem time_pos : 0 < T w c :=
  div_pos_of_neg_of_neg (neg_lt_zero.mpr zero_lt_one) h.negative

theorem hasDerivAt_X (t x : ℝ) :
    HasDerivAt (X w t) (1 + t * deriv w x) x :=
  (hasDerivAt_id' x).add ((h.d₁ x).hasDerivAt.const_mul t)

theorem spacing (t : ℝ) :
    deriv (X w t) = fun x => 1 + t * deriv w x :=
  funext fun x => (h.hasDerivAt_X t x).deriv

theorem spacing_deriv (t : ℝ) :
    deriv (deriv (X w t)) = fun x => t * deriv (deriv w) x := by
  rw [h.spacing]
  exact funext fun x => (((h.d₂ x).hasDerivAt.const_mul t).const_add 1).deriv

theorem spacing_center (t : ℝ) : deriv (X w t) c = 1 - t / T w c := by
  rw [h.spacing, T, div_div_eq_mul_div]
  rw [div_neg, div_one, sub_neg_eq_add]

theorem spacing_lower {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    1 - t / T w c ≤ deriv (X w t) x := by
  rw [← h.spacing_center, h.spacing]
  exact add_le_add_left (mul_le_mul_of_nonneg_left (h.minimum x) ht) _

theorem spacing_pos {t : ℝ} (ht : 0 ≤ t) (hb : t < T w c) (x : ℝ) :
    0 < deriv (X w t) x := by
  apply lt_of_lt_of_le _ (h.spacing_lower ht x)
  exact sub_pos.mpr ((div_lt_one h.time_pos).mpr hb)

theorem terminal_zero : deriv (X w (T w c)) c = 0 := by
  rw [h.spacing_center, div_self h.time_pos.ne', sub_self]

theorem terminal_pos {x : ℝ} (hx : x ≠ c) :
    0 < deriv (X w (T w c)) x := by
  have hp := mul_lt_mul_of_pos_left (h.strict x hx) h.time_pos
  have hz := h.terminal_zero
  rw [h.spacing] at hz ⊢
  exact hz ▸ (show 1 + T w c * deriv w c < 1 + T w c * deriv w x from
    add_lt_add_left hp _)

/-- On the whole closed time slab, the spacing vanishes at just one pair. -/
theorem first_zero {t x : ℝ} (ht : 0 ≤ t) (hb : t ≤ T w c) :
    deriv (X w t) x = 0 ↔ t = T w c ∧ x = c := by
  constructor
  · intro hz
    rcases hb.eq_or_lt with he | hl
    · subst t
      refine ⟨rfl, ?_⟩
      by_contra hx
      exact (h.terminal_pos hx).ne' hz
    · exact ((h.spacing_pos ht hl x).ne' hz).elim
  · rintro ⟨rfl, rfl⟩
    exact h.terminal_zero

/-- At the first zero the second derivative is zero and the third is positive. -/
theorem cubic_contact :
    deriv (deriv (X w (T w c))) c = 0 ∧
    HasDerivAt (deriv (deriv (X w (T w c)))) (T w c * deriv (deriv (deriv w)) c) c ∧
    0 < deriv (deriv (deriv (X w (T w c)))) c := by
  rw [h.spacing_deriv]
  have hd := h.d₃.hasDerivAt.const_mul (T w c)
  exact ⟨by simp [h.stationary], hd, hd.deriv.symm ▸ mul_pos h.time_pos h.cubic⟩

theorem increasing_before {t : ℝ} (ht : 0 ≤ t) (hb : t < T w c) :
    StrictMono (X w t) := strictMono_of_deriv_pos (h.spacing_pos ht hb)

theorem increasing_terminal : StrictMono (X w (T w c)) := by
  have hc : Continuous (X w (T w c)) :=
    continuous_iff_continuousAt.mpr fun x => (h.hasDerivAt_X (T w c) x).continuousAt
  have hl : StrictMonoOn (X w (T w c)) (Iic c) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic c) hc.continuousOn
    rw [interior_Iic]
    exact fun x hx => h.terminal_pos (ne_of_lt hx)
  have hr : StrictMonoOn (X w (T w c)) (Ici c) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici c) hc.continuousOn
    rw [interior_Ici]
    exact fun x hx => h.terminal_pos (ne_of_gt hx)
  intro x y hxy
  rcases le_or_gt y c with hy | hy
  · exact hl (hxy.le.trans hy) hy hxy
  rcases le_or_gt c x with hx | hx
  · exact hr hx hy.le hxy
  exact (hl hx.le (show c ≤ c from le_rfl) hx).trans (hr (show c ≤ c from le_rfl) hy.le hy)

/-- Bounded speed, as for a datum constant on both tails, gives surjectivity. -/
theorem bijective {t M : ℝ} (ht : 0 ≤ t) (hb : t ≤ T w c)
    (hw : ∀ x, |w x| ≤ M) : Function.Bijective (X w t) := by
  have hm : StrictMono (X w t) := by
    rcases hb.eq_or_lt with he | hl
    · rw [he]
      exact h.increasing_terminal
    · exact h.increasing_before ht hl
  refine ⟨hm.injective, fun y => ?_⟩
  have hc : Continuous (X w t) := continuous_iff_continuousAt.mpr fun x => (h.hasDerivAt_X t x).continuousAt
  apply intermediate_value_univ (y - t * M) (y + t * M) hc
  unfold X
  constructor
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hw (y - t * M))).2 ht]
  · linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hw (y + t * M))).1 ht]


/-- The label map ξ need only be differentiable on the branch in use. -/
theorem label_spacing {ξ : ℝ → ℝ} {a : ℝ} (hξ : DifferentiableAt ℝ ξ a) (t : ℝ) :
    deriv (X w t ∘ ξ) a = (1 + t * deriv w (ξ a)) * deriv ξ a :=
  ((h.hasDerivAt_X t (ξ a)).comp a hξ.hasDerivAt).deriv

theorem label_time {ξ : ℝ → ℝ} {a : ℝ} (hξ : DifferentiableAt ℝ ξ a) (t : ℝ) :
    deriv (X w t ∘ ξ) a = deriv (X w (T w c) ∘ ξ) a + (t - T w c) * deriv (w ∘ ξ) a := by
  rw [h.label_spacing hξ, h.label_spacing hξ,
    (((h.d₁ (ξ a)).hasDerivAt).comp a hξ.hasDerivAt).deriv]
  ring

theorem label_pos {ξ : ℝ → ℝ} {a t : ℝ} (hξ : DifferentiableAt ℝ ξ a)
    (hp : 0 < deriv ξ a) (ht : 0 ≤ t) (hb : t < T w c) :
    0 < deriv (X w t ∘ ξ) a := by
  rw [h.label_spacing hξ]
  have hs := h.spacing_pos ht hb (ξ a)
  rw [h.spacing] at hs
  exact mul_pos hs hp

end Compression
end
end Cusp.Plane


/-! ## Flux -/

/-!
# Normal fluxes and the low order multiplier

The statements are pointwise and apply to any real vector space.  The bilinear
form `B` represents the symmetrizer at the point.  The finite index set can
have any number of transverse directions.
-/

namespace Cusp.Flux

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V]
variable (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (M : V →ₗ[ℝ] V)

/-- The transverse state column after the slope correction. -/
noncomputable def corrected (R Y : V) (J k : ℝ) : V := Y - (k / J) • R

/-- Both geometric columns have this form, with different choices of X and b. -/
def geometric (R X : V) (J b : ℝ) : V := J • X - b • R

theorem corrected_to_geometric (R Y : V) (J k : ℝ) (hJ : J ≠ 0) :
    J • corrected R Y J k = geometric R Y J k := by
  simp [corrected, geometric, smul_sub, smul_smul, mul_div_cancel₀ _ hJ]

theorem recover_slope (ℓ : V →ₗ[ℝ] ℝ) (R Y : V)
    (hR : ℓ R = 1) (hY : ℓ Y = 0) (J k : ℝ) :
    ℓ (corrected R Y J k) = -(k / J) := by
  simp [corrected, map_smul, hR, hY]

theorem recover_transverse (ℓ : V →ₗ[ℝ] ℝ) (R Y : V)
    (hR : ℓ R = 1) (hY : ℓ Y = 0) (J k : ℝ) :
    corrected R Y J k - ℓ (corrected R Y J k) • R = Y := by
  rw [recover_slope ℓ R Y hR hY]
  simp [corrected]

/-- Combining the reduced rows kills all scalar derivative terms.
The proof treats the full transverse sum, before any energy estimate. -/
theorem frozen_state (s : Finset ι) (C : ι → V →ₗ[ℝ] V)
    (R : V) (Ri : ι → V) (hR : M R = 0) (hRi : ∀ i, M (Ri i) = C i R)
    (J a : ℝ) (b : ι → ℝ) (v ev : V) (Y eY : ι → V)
    (hv : v + a • R - J • (∑ i ∈ s, b i • Ri i) = ev)
    (hy : ∀ i, Y i + b i • R = eY i) :
    M v + J • (∑ i ∈ s, C i (Y i)) =
      M ev + J • (∑ i ∈ s, C i (eY i)) := by
  rw [← hv]
  simp only [← hy, map_add, map_sub, map_smul, map_sum, hR, hRi,
    smul_zero, add_zero, Finset.sum_add_distrib, smul_add]
  abel

/-- In the transverse row, mixed derivatives of the slopes cancel
after the equation for the subtracted column is removed. -/
theorem frozen_corrected (s : Finset ι) (C : ι → V →ₗ[ℝ] V)
    (R : V) (Ri : ι → V) (hRi : ∀ i, M (Ri i) = C i R)
    (J b ek : ℝ) (d : ι → ι → ℝ) (hd : ∀ i j, d i j = d j i)
    (i : ι) (ew ec : V) :
    (J • ew - (J * b) • R + M (ec + ∑ j ∈ s, d i j • Ri j)) -
      ((ek - J * b) • R + ∑ j ∈ s, d j i • C j R) =
      J • ew + M ec - ek • R := by
  have hs : M (∑ j ∈ s, d i j • Ri j) = ∑ j ∈ s, d j i • C j R := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hRi, hd i j]
  rw [map_add, hs, sub_smul]
  abel

/-- Before dividing by J the singular part has two factors of J.
In particular this identity also holds at zero spacing. -/
theorem geometric_numerator (R X : V)
    (hM : ∀ x y, B (M x) y = B x (M y)) (hR : M R = 0) (J b : ℝ) :
    B (geometric R X J b) (M (geometric R X J b)) = J ^ 2 * B X (M X) := by
  have h : B R (M X) = 0 := by rw [← hM, hR]; simp
  simp [geometric, map_smul, hR, h, smul_eq_mul]
  ring

/-- The full normal flux of the slope and spacing columns.
Here X is J times the longitudinal unknown plus the polarization increments. -/
theorem geometric_flux (s : Finset ι) (R v : V) (Ri Y : ι → V)
    (hM : ∀ x y, B (M x) y = B x (M y)) (hR : M R = 0)
    (J b : ℝ) (k : ι → ℝ) (hJ : J ≠ 0) :
    let X := J • v + ∑ i ∈ s, k i • Ri i
    let G := geometric R X J b
    let Gi := fun i => geometric R (Y i) J (k i)
    (B G (M G) + ∑ i ∈ s, B (Gi i) (M (Gi i))) / J =
      J * (∑ i ∈ s, B (Y i) (M (Y i))) + J * B X (M X) := by
  dsimp only
  simp only [geometric_numerator B M R _ hM hR, ← Finset.mul_sum]
  apply (div_eq_iff hJ).2
  ring

/-- The multiplicity p of time derivatives is retained exactly. -/
theorem top_pairing (s : Finset ι) (C : ι → V →ₗ[ℝ] V)
    (v Z : V) (Y : ι → V) (p Jt : ℝ)
    (hz : Z = M v + ∑ i ∈ s, C i (Y i)) :
    -2 * p * Jt * B Z (M v) =
      -2 * p * Jt * B Z Z + 2 * p * Jt * B Z (∑ i ∈ s, C i (Y i)) := by
  have h : M v = Z - ∑ i ∈ s, C i (Y i) := by rw [hz, add_sub_cancel_right]
  rw [h, map_sub]
  ring

/-- The scalar h stands for νω in the multiplier. -/
def test (h : ℝ) (Z : V) : V := Z - h • M Z

theorem test_commutes (h : ℝ) (Z : V) :
    M (test M h Z) = test M h (M Z) := by simp [test, map_smul]

theorem test_self_adjoint (hM : ∀ x y, B (M x) y = B x (M y))
    (h : ℝ) (x y : V) : B (test M h x) y = B x (test M h y) := by
  simp [test, hM, map_smul, smul_eq_mul]

theorem normal_self_adjoint (hM : ∀ x y, B (M x) y = B x (M y))
    (h : ℝ) (x y : V) : B (test M h (M x)) y = B x (test M h (M y)) := by
  rw [test_self_adjoint B M hM, hM, test_commutes]

/-- Only the component Z₁ outside the kernel can pair with the source M Q. -/
theorem source_pairing (hM : ∀ x y, B (M x) y = B x (M y))
    (h : ℝ) (Z₁ Z₀ Q : V) (hz : M Z₀ = 0) :
    B (test M h (Z₁ + Z₀)) (M Q) = B (test M h (M Z₁)) Q := by
  rw [← hM, test_commutes, map_add, hz, add_zero]

/-- The weight in the normal flux multiplies a square with a minus sign. -/
theorem normal_square (hM : ∀ x y, B (M x) y = B x (M y))
    (h : ℝ) (Z : V) :
    B Z (test M h (M Z)) = B Z (M Z) - h * B (M Z) (M Z) := by
  simp [test, map_smul, smul_eq_mul, hM]

/-- A spectral lower bound on the complementary component turns the
negative square into the desired coercive term. No sign of M is used. -/
theorem negative_square (hM : ∀ x y, B (M x) y = B x (M y))
    (Z₁ Z₀ : V) (hz : M Z₀ = 0) (c ν : ℝ) (hν : 0 ≤ ν)
    (hgap : c * B Z₁ Z₁ ≤ B (M Z₁) (M Z₁)) :
    -ν * B (Z₁ + Z₀) (M (M (Z₁ + Z₀))) ≤ -ν * c * B Z₁ Z₁ := by
  rw [← hM, map_add, hz, add_zero, mul_assoc]
  exact mul_le_mul_of_nonpos_left hgap (neg_nonpos.mpr hν)

/-- Assuming the squared length of h M Z is at most a quarter of that of Z,
derive the density bounds and the squared length bound for T Z. -/
theorem test_bounds (hs : ∀ x y, B x y = B y x) (hp : ∀ x, 0 ≤ B x x)
    (h : ℝ) (Z : V) (hsmall : 4 * B (h • M Z) (h • M Z) ≤ B Z Z) :
    B Z Z / 2 ≤ B Z (test M h Z) ∧
    B Z (test M h Z) ≤ 3 * B Z Z / 2 ∧
    B (test M h Z) (test M h Z) ≤ 9 * B Z Z / 4 := by
  let W := h • M Z
  change 4 * B W W ≤ B Z Z at hsmall
  change B Z Z / 2 ≤ B Z (Z - W) ∧ B Z (Z - W) ≤ 3 * B Z Z / 2 ∧
    B (Z - W) (Z - W) ≤ 9 * B Z Z / 4
  have ha := hp (Z + (2 : ℝ) • W)
  have hb := hp (Z - (2 : ℝ) • W)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, hs W Z] at ha hb ⊢
  constructor
  · linarith
  constructor <;> linarith

/-- Differentiate M R = 0 at a point, with dM and dR denoting the
derivative data. This shows the derivative of B M has no pure kernel term. -/
theorem kernel_derivative (hM : ∀ x y, B (M x) y = B x (M y))
    (R dR : V) (hR : M R = 0) (dM : V →ₗ[ℝ] V)
    (dB : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hd : dM R + M dR = 0) :
    dB R (M R) + B R (dM R) = 0 := by
  have h : dM R = - M dR := eq_neg_of_add_eq_zero_left hd
  rw [hR, h, map_neg, ← hM, hR]
  simp

theorem kernel_splitting (D : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ x y, D x y = D y x)
    (R Z₁ : V) (b : ℝ) (hR : D R R = 0) :
    D (Z₁ + b • R) (Z₁ + b • R) = D Z₁ Z₁ + 2 * D Z₁ (b • R) := by
  simp [map_smul, smul_eq_mul, hR, hs R Z₁]
  ring

end Cusp.Flux


/-! ## Weights -/

namespace Cusp.Weights

noncomputable section

/-! Mixed derivative weights from §§7–9. Orders are allowed to be real so
that the bounds apply directly after casting any natural derivative counts.
The dimension and the cardinality of a product remain natural numbers. -/

/-- The spatial derivatives used in the pointwise estimate. -/
def sob (d : ℕ) : ℕ := d / 2 + 1

/-- The last order through which every time weight is one. -/
def s₀ (d : ℕ) : ℝ := 8 * (sob d : ℝ)

theorem sob_ge_two {d : ℕ} (hd : 2 ≤ d) : (2 : ℝ) ≤ sob d := by
  have h : 2 ≤ sob d := by unfold sob; omega
  exact_mod_cast h

theorem sob_range (d : ℕ) : d < 2 * sob d ∧ 2 * sob d ≤ d + 2 := by
  unfold sob
  omega

def degree (n p : ℝ) : ℝ := 9 / 10 * n + 3 / 10 * p

def b (s n p : ℝ) : ℝ := max 0 (degree n p - 6 / 5 * s)

def ρ (μ s n p : ℝ) : ℝ := μ ^ b s n p

variable {s n p N m q μ C : ℝ}

theorem b_nonneg (s n p : ℝ) : 0 ≤ b s n p := le_max_left _ _

theorem b_ge_raw (s n p : ℝ) : degree n p - 6 / 5 * s ≤ b s n p :=
  le_max_right _ _

theorem b_zero (hp : p ≤ n) (hn : n ≤ s) : b s n p = 0 := by
  unfold b degree
  exact max_eq_left (by linarith)

theorem weight_one (μ : ℝ) (hp : p ≤ n) (hn : n ≤ s) : ρ μ s n p = 1 := by
  rw [ρ, b_zero hp hn, Real.rpow_zero]

theorem b_mono (s : ℝ) (hm : m ≤ n) (hq : q ≤ p) : b s m q ≤ b s n p := by
  apply max_le_max_left
  unfold degree
  linarith

/-- The positive part does not enlarge a nonnegative increment. -/
theorem b_cost (s : ℝ) {a : ℝ} (ha : 0 ≤ a)
    (h : degree m q ≤ degree n p + a) : b s m q ≤ b s n p + a := by
  exact max_le (add_nonneg (b_nonneg s n p) ha) (by linarith [b_ge_raw s n p])

theorem space_step (s n p : ℝ) :
    0 ≤ b s (n+1) p - b s n p ∧ b s (n+1) p - b s n p ≤ 9/10 := by
  constructor
  · exact sub_nonneg.mpr (b_mono s (by linarith) le_rfl)
  · have h := b_cost (m := n+1) (q := p) (n := n) (p := p)
      s (a := 9/10) (by norm_num) (by unfold degree; linarith)
    linarith

theorem time_step (s n p : ℝ) :
    0 ≤ b s (n+1) (p+1) - b s n p ∧ b s (n+1) (p+1) - b s n p ≤ 6/5 := by
  constructor
  · exact sub_nonneg.mpr (b_mono s (by linarith) (by linarith))
  · have h := b_cost (m := n+1) (q := p+1) (n := n) (p := p)
      s (a := 6/5) (by norm_num) (by unfold degree; linarith)
    linarith

theorem exchange_cost (s n p : ℝ) :
    0 ≤ b s n (p+1) - b s n p ∧ b s n (p+1) - b s n p ≤ 3/10 := by
  constructor
  · exact sub_nonneg.mpr (b_mono s le_rfl (by linarith))
  · have h := b_cost (m := n) (q := p+1) (n := n) (p := p)
      s (a := 3/10) (by norm_num) (by unfold degree; linarith)
    linarith

theorem top_threshold {d : ℕ} (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ N) :
    2 ≤ 9/10 * N - 6/5 * s₀ d := by
  unfold s₀ at *
  linarith [sob_ge_two hd]

theorem top_active (ht : 2 ≤ 9/10 * N - 6/5 * s) (hp : 0 ≤ p) :
    b s N p = degree N p - 6/5 * s := by
  unfold b degree
  exact max_eq_right (by linarith)

/-- At the last order exchanging a time derivative for a spatial one
decreases the exponent by exactly 3/10. -/
theorem top_exchange (ht : 2 ≤ 9/10 * N - 6/5 * s) (hp : 0 ≤ p) :
    b s N (p+1) - b s N p = 3/10 := by
  rw [top_active ht (show 0 ≤ p+1 by linarith), top_active ht hp]
  unfold degree
  ring

theorem transverse_gain (hμ : 0 < μ) (ht : 2 ≤ 9/10 * N - 6/5 * s) (hp : 0 ≤ p) :
    ρ μ s N (p+1) / ρ μ s N p = μ ^ (3/10 : ℝ) := by
  unfold ρ
  rw [← Real.rpow_sub hμ, top_exchange ht hp]

theorem transverse_cost (s n p : ℝ) (hμ : 0 < μ) (h1 : μ ≤ 1) :
    ρ μ s n p / ρ μ s (n+1) p ≤ μ ^ (-(9/10) : ℝ) := by
  unfold ρ
  rw [← Real.rpow_sub hμ]
  apply Real.rpow_le_rpow_of_exponent_ge hμ h1
  linarith [(space_step s n p).2]

theorem single_factor_gain (ht : 2 ≤ 9/10 * N - 6/5 * s) (hp : 0 ≤ p)
    (hm : m ≤ N - 1) (hq : q ≤ p + 1) :
    1/10 ≤ b s N p - b s m q - 1/2 := by
  rw [top_active ht hp]
  suffices b s m q ≤ degree N p - 6/5 * s - 3/5 by linarith
  unfold b degree
  exact max_le (by linarith) (by linarith)

theorem commutator_cost (s : ℝ) (hm : m ≤ n) (hq : q ≤ p+1) :
    b s m q - b s n p + 1/2 ≤ 4/5 := by
  have h := b_cost (m := m) (q := q) (n := n) (p := p)
    s (a := 3/10) (by norm_num) (by unfold degree; linarith)
  linarith

theorem top_margin (s : ℝ) (hp : p ≤ N) :
    3/20 * N - 6/5 * s ≤ b s N p - (1 + 1/20) * p := by
  have h := b_ge_raw s N p
  unfold degree at h
  linarith

theorem top_absorption (hp : p ≤ N) (hN : 6/5 * s + C + 1 < 3/20 * N) :
    1 < b s N p - (1 + 1/20) * p - C := by
  linarith [top_margin s hp]

/-- A single finite order works for every time count and all higher orders. -/
theorem choose_order (d : ℕ) (C : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 * s₀ d ≤ (N : ℝ) ∧
      ∀ p : ℝ, p ≤ N → 1 < b (s₀ d) N p - (1 + 1/20) * p - C := by
  obtain ⟨N₀, h⟩ := exists_nat_gt (max (2 * s₀ d) (20/3 * (6/5 * s₀ d + C + 1)))
  refine ⟨N₀, ?_⟩
  intro N hn
  have hn' : (N₀ : ℝ) ≤ N := by exact_mod_cast hn
  obtain ⟨h₁, h₂⟩ := max_lt_iff.mp h
  refine ⟨by linarith, ?_⟩
  intro p hp
  exact top_absorption hp (by linarith)


/-- Another high factor leaves room for the spatial Sobolev derivatives. -/
theorem room_for_embedding {h a c : ℝ} (hh : 2 ≤ h) (hc : 7*h ≤ c)
    (hcount : a+c ≤ n+1) : a+h ≤ n := by
  linarith

/-- The extra derivatives in the pointwise bound are all spatial. -/
theorem high_factor {h a t u : ℝ} (hh : 2 ≤ h) (ha : 7*h ≤ a)
    (ht : 0 ≤ t) (hu : u ≤ h) :
    b (8*h) (a+u) t ≤ degree a t - 9/10 * (8*h-h) := by
  unfold b degree
  exact max_le (by linarith) (by linarith)

theorem margin_of_card {h l : ℝ} (hh : 2 ≤ h) (hl : 2 ≤ l) :
    19/5 ≤ l * (9/10 * (8*h-h) - 1/2) - 6/5 * (8*h+1) := by
  have hpos : 0 ≤ 9/10 * (8*h-h) - 1/2 := by linarith
  linarith [mul_le_mul_of_nonneg_right hl hpos]

variable {ι : Type*}

/-- The sum of the mixed orders uses at most one extra time derivative. -/
theorem degree_sum (S : Finset ι) (a t : ι → ℝ)
    (ha : ∑ i ∈ S, a i ≤ n+1) (ht : ∑ i ∈ S, t i ≤ p+1) :
    ∑ i ∈ S, degree (a i) (t i) ≤ degree n p + 6/5 := by
  unfold degree
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Each index of S labels one high factor, so repeated factors are allowed.
The exponent on the left of the product estimate includes the cost 1/2
for removing the square root of the spacing from every high factor. -/
theorem several_high {d : ℕ} (hd : 2 ≤ d)
    (S : Finset ι) (hS : 2 ≤ S.card) (a t u : ι → ℝ)
    (ha : ∑ i ∈ S, a i ≤ n+1) (ht : ∑ i ∈ S, t i ≤ p+1)
    (hhigh : ∀ i ∈ S, 7 * (sob d : ℝ) ≤ a i)
    (htime : ∀ i ∈ S, 0 ≤ t i) (hspace : ∀ i ∈ S, u i ≤ (sob d : ℝ)) :
    19/5 ≤ b (s₀ d) n p -
      ∑ i ∈ S, (b (s₀ d) (a i + u i) (t i) + 1/2) := by
  have hh := sob_ge_two hd
  have hl : (2 : ℝ) ≤ S.card := by exact_mod_cast hS
  have hsum : (∑ i ∈ S, (b (s₀ d) (a i + u i) (t i) + 1/2)) ≤
      ∑ i ∈ S, (degree (a i) (t i) - (9/10 * (8 * (sob d : ℝ) - sob d) - 1/2)) := by
    apply Finset.sum_le_sum
    intro i hi
    unfold s₀
    linarith only [high_factor hh (hhigh i hi) (htime i hi) (hspace i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hraw := b_ge_raw (s₀ d) n p
  unfold s₀ at hraw hsum ⊢
  linarith only [hraw, hsum, margin_of_card hh hl, degree_sum S a t ha ht]

end
end Cusp.Weights


/-! ## Closure -/

/-!
# Absorption in the two energy inequalities

These are real inequalities on a single time slice in Sections 9 and 10.
The two estimates obtained by integration on the strip are hypotheses.
The derivative values are real numbers. No differentiation of a PDE solution
or analytic estimate for a commutator is asserted here.
-/

namespace Cusp.Closure

/-- The width δ must meet all three numerical restrictions and lie in the interval
where the cutoff is one. D bounds the coefficient of ν δ and M the matrix norm. -/
structure Admissible (c₀ cM D M radius K ζ ν δ : ℝ) : Prop where
  zeta_pos : 0 < ζ
  zeta_small : ζ < c₀ / 8
  nu_large : 1 ≤ ν
  flux : K + 2 ≤ ν * cM
  width_pos : 0 < δ
  width : δ ≤ radius
  remainder : D * ν * δ ≤ min (c₀ / 4) 1
  drift : 2 * ν * δ ≤ 1
  multiplier : 2 * ν * δ * M ≤ 1 / 2

/-- K may depend arbitrarily on the first choice ζ. It must already be fixed
when ν and then δ are chosen. -/
theorem choose_parameters {c₀ cM D M radius : ℝ}
    (h₀ : 0 < c₀) (hm : 0 < cM) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hr : 0 < radius) (K : ℝ → ℝ) :
    ∃ ζ ν δ : ℝ, Admissible c₀ cM D M radius (K ζ) ζ ν δ := by
  let ζ := c₀ / 16
  let ν := max 1 ((K ζ + 2) / cM)
  have hν : 1 ≤ ν := le_max_left _ _
  have hν₀ : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hflux : K ζ + 2 ≤ ν * cM :=
    (div_le_iff₀ hm).mp (le_max_right _ _)
  let L := D * ν + 2 * ν + 2 * ν * M
  have hDν := mul_nonneg hD hν₀.le
  have hνM : 0 ≤ 2 * ν * M := by positivity
  have hL : 0 < L := by unfold L; linarith
  let b := min (c₀ / 4) (1 / 2)
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  let δ := min radius (b / L)
  have hδ : 0 < δ := lt_min hr (div_pos hb hL)
  have hwidth : δ ≤ radius := min_le_left _ _
  have hsmall : δ * L ≤ b := (le_div_iff₀ hL).mp (min_le_right _ _)
  have hcut (a : ℝ) (ha : a ≤ L) : a * δ ≤ b := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left ha hδ.le).trans hsmall
  have hb₀ : b ≤ c₀ / 4 := min_le_left _ _
  have hb₁ : b ≤ 1 / 2 := min_le_right _ _
  refine ⟨ζ, ν, δ, ⟨?_, ?_, hν, hflux, hδ, hwidth, ?_, ?_, ?_⟩⟩
  · unfold ζ
    positivity
  · unfold ζ
    linarith
  · exact (hcut (D * ν) (by unfold L; linarith)).trans
      (le_min hb₀ (by linarith only [hb₁]))
  · exact (hcut (2 * ν) (by unfold L; linarith)).trans (by linarith only [hb₁])
  · rw [mul_right_comm (2 * ν) δ M]
    exact (hcut (2 * ν * M) (by unfold L; linarith)).trans hb₁

/-- The two completed squares in the estimate for the central source.
In the application Z denotes the number μ ^ (-3/10) * F. -/
theorem central_pairing {A ζ : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ) (X Y Z : ℝ) :
    A * X^2 + A * X * Y + A * X * Z ≤
      ζ * Y^2 + (A + A^2 / (4*ζ) + A/2) * X^2 + A/2 * Z^2 := by
  have hxy : A * X * Y - ζ * Y^2 ≤ A^2 / (4*ζ) * X^2 := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (by positivity : 0 < 4 * ζ)).mpr
    linarith only [sq_nonneg (A * X - 2 * ζ * Y)]
  linarith only [hxy, mul_nonneg hA (sq_nonneg (X - Z))]

/-- One unit of the coefficient of each highest order energy remains after
the loss from differentiating J in time and the common local error. -/
theorem margin {p N s₀ b Cstar : ℝ} (hp : p ≤ N)
    (hb : 9/10 * N + 3/10 * p - 6/5 * s₀ ≤ b)
    (hN : 6/5 * s₀ + Cstar + 1 < 3/20 * N) :
    1 < b - (1 + 1/20) * p - Cstar := by
  linarith

/-- Summing at the original indices leaves a coefficient independent of the
cardinality of S. The variable w is the compression rate -μ'/μ. -/
theorem high_absorption {ι : Type*} (S : Finset ι) (E b p : ι → ℝ)
    {N s₀ Cstar w high' err : ℝ}
    (hE : ∀ i ∈ S, 0 ≤ E i) (hp : ∀ i ∈ S, p i ≤ N)
    (hb : ∀ i ∈ S, 9/10 * N + 3/10 * p i - 6/5 * s₀ ≤ b i)
    (hN : 6/5 * s₀ + Cstar + 1 < 3/20 * N) (hw : 0 ≤ w)
    (high : high' ≤ -2 * w * (∑ i ∈ S, (b i - (1 + 1/20) * p i - Cstar) * E i)
      + err) :
    high' + 2 * w * (∑ i ∈ S, E i) ≤ err := by
  have hs : (∑ i ∈ S, E i) ≤
      ∑ i ∈ S, (b i - (1 + 1/20) * p i - Cstar) * E i := by
    apply Finset.sum_le_sum
    intro i hi
    exact le_mul_of_one_le_left (hE i hi) (margin (hp i hi) (hb i hi) hN).le
  linarith only [high, mul_le_mul_of_nonneg_left hs hw]

/-- Both central squares retain the same positive coefficient. -/
theorem low_absorption {c₀ cM D M radius K ζ ν δ low' X Y err : ℝ}
    (h : Admissible c₀ cM D M radius K ζ ν δ)
    (low : low' ≤ (-c₀ + 2*ζ + D*ν*δ) * Y^2 + (-ν*cM + K + D*ν*δ) * X^2 + err) :
    low' + min (c₀/2) 1 * (X^2 + Y^2) ≤ err := by
  have hx : -ν * cM + K + D*ν*δ ≤ -(min (c₀/2) 1) := by
    linarith only [h.flux, h.remainder.trans (min_le_right _ _),
      min_le_right (c₀/2) (1 : ℝ)]
  have hy : -c₀ + 2*ζ + D*ν*δ ≤ -(min (c₀/2) 1) := by
    linarith only [h.zeta_small, h.remainder.trans (min_le_left _ _),
      min_le_left (c₀/2) (1 : ℝ)]
  linarith only [low, mul_le_mul_of_nonneg_right hx (sq_nonneg X),
    mul_le_mul_of_nonneg_right hy (sq_nonneg Y)]

/-- A single coefficient suffices for both integrable remainders.
The comparison of the full norm F with the cutoff energy E is used here,
after both absorptions. -/
theorem errors {μ F ε E A B K : ℝ} (hμ : 0 < μ) (hμ₁ : μ ≤ 1)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (compare : F^2 ≤ K * (E + ε^2)) :
    A * (μ ^ (-(4:ℝ)/5) * F^2 + ε^2) +
    B * (μ ^ (-(9:ℝ)/10) * F^2 + ε^2) ≤
    (A+B) * (K+1) * μ ^ (-(9:ℝ)/10) * (E + ε^2) := by
  let q := μ ^ (-(9:ℝ)/10)
  have hq : 1 ≤ q := by
    rw [← Real.rpow_zero μ]
    exact Real.rpow_le_rpow_of_exponent_ge hμ hμ₁ (by norm_num)
  have hqp : 0 ≤ q := zero_le_one.trans hq
  have h4 : μ ^ (-(4:ℝ)/5) ≤ q :=
    Real.rpow_le_rpow_of_exponent_ge hμ hμ₁ (by norm_num)
  have hε : ε^2 ≤ q * (E + ε^2) :=
    (le_add_of_nonneg_left hE).trans
      (le_mul_of_one_le_left (add_nonneg hE (sq_nonneg ε)) hq)
  have hcommon : q * F^2 + ε^2 ≤ q * (K * (E + ε^2)) + q * (E + ε^2) :=
    add_le_add (mul_le_mul_of_nonneg_left compare hqp) hε
  calc
    _ ≤ A * (q * F^2 + ε^2) + B * (q * F^2 + ε^2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_right h4 (sq_nonneg F)) le_rfl) hA) le_rfl
    _ = (A+B) * (q * F^2 + ε^2) := by ring
    _ ≤ (A+B) * (q * (K * (E + ε^2)) + q * (E + ε^2)) :=
        mul_le_mul_of_nonneg_left hcommon (add_nonneg hA hB)
    _ = _ := by unfold q; ring

/-- The scalar closed estimate (10.6) for one time slice.
The top and lower derivative values are high' and low'. Here w = -μ'/μ,
e i is the top energy at index i, and E is the total cutoff energy. -/
theorem closed_estimate {ι : Type*} (S : Finset ι) (e b p : ι → ℝ)
    {N s₀ Cstar w high' low' X Y F ε μ E A B K : ℝ}
    {c₀ cM D M radius L ζ ν δ : ℝ}
    (h : Admissible c₀ cM D M radius L ζ ν δ)
    (he : ∀ i ∈ S, 0 ≤ e i) (hp : ∀ i ∈ S, p i ≤ N)
    (hb : ∀ i ∈ S, 9/10 * N + 3/10 * p i - 6/5 * s₀ ≤ b i)
    (hN : 6/5 * s₀ + Cstar + 1 < 3/20 * N) (hw : 0 ≤ w)
    (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (compare : F^2 ≤ K * (E + ε^2))
    (high : high' ≤ -2 * w * (∑ i ∈ S, (b i - (1 + 1/20) * p i - Cstar) * e i)
      + A * (μ ^ (-(4:ℝ)/5) * F^2 + ε^2))
    (low : low' ≤ (-c₀ + 2*ζ + D*ν*δ) * Y^2 + (-ν*cM + L + D*ν*δ) * X^2
      + B * (μ ^ (-(9:ℝ)/10) * F^2 + ε^2)) :
    high' + low' + 2 * w * (∑ i ∈ S, e i) + min (c₀/2) 1 * (X^2 + Y^2) ≤
      (A+B) * (K+1) * μ ^ (-(9:ℝ)/10) * (E + ε^2) := by
  have H := high_absorption S e b p he hp hb hN hw high
  have G := low_absorption h low
  have total := (add_le_add H G).trans (errors hμ hμ₁ hE hA hB compare)
  rw [add_right_comm high' low', add_assoc]
  exact total

end Cusp.Closure


/-! ## Time -/

/-!
Right-hand comparison for §§7, 10–11 of Cusps in Any Dimension.

The minimum can switch labels. All derivatives here are right derivatives.
On each closed regular time interval we use the explicit comparison function
  P(t) = K / (c (1-s)) * μ(t)^(1-s).
Its derivative is at most -K μ^(-s). No integral primitive or left derivative of
the minimum is needed. This formulation is uniform as the right endpoint approaches T.
-/

noncomputable section
open Set
namespace Cusp.Time

variable {a b c K s : ℝ} {μ u E : ℝ → ℝ}

/-- A pointwise upper bound on right derivatives gives a comparison with a constant. -/
theorem nonincrease
    (hab : a ≤ b) (hc : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt u d (Ici t) t ∧ d ≤ 0) :
    u b ≤ u a := by
  classical
  let D (t : ℝ) := if h : t ∈ Ico a b then (hd t h).choose else (0 : ℝ)
  have facts (t : ℝ) (ht : t ∈ Ico a b) :
      HasDerivWithinAt u (D t) (Ici t) t ∧ D t ≤ 0 := by
    simpa only [D, dif_pos ht] using (hd t ht).choose_spec
  exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ => u a) (B' := fun _ => 0)
    hc (fun t ht => (facts t ht).1) le_rfl continuousOn_const
    (fun t _ => (hasDerivAt_const t (u a)).hasDerivWithinAt)
    (fun t ht => (facts t ht).2) (right_mem_Icc.mpr hab)

/-- The minimum spacing on a regular interval. Its derivative may jump. -/
structure Clock (μ : ℝ → ℝ) (a b c : ℝ) : Prop where
  ordered : a ≤ b
  rate : 0 < c
  cont : ContinuousOn μ (Icc a b)
  pos : ∀ t ∈ Icc a b, 0 < μ t
  initial : μ a ≤ 1
  falls : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt μ d (Ici t) t ∧ d ≤ -c

def potential (s K c x : ℝ) := K / (c * (1-s)) * x ^ (1-s)

theorem Clock.bounds (w : Clock μ a b c) (hs : s < 1) (hk : 0 ≤ K) :
    0 ≤ potential s K c (μ b) ∧
    potential s K c (μ a) ≤ K / (c * (1-s)) := by
  have h0 := sub_pos.mpr hs
  have h1 := div_nonneg hk (mul_pos w.rate h0).le
  constructor
  · exact mul_nonneg h1 (Real.rpow_nonneg (w.pos b ⟨w.ordered,le_rfl⟩).le _)
  · exact mul_le_of_le_one_right h1
      (Real.rpow_le_one (w.pos a ⟨le_rfl,w.ordered⟩).le w.initial h0.le)

theorem Clock.continuousPotential (w : Clock μ a b c) (hs : s < 1) (K : ℝ) :
    ContinuousOn (fun t => potential s K c (μ t)) (Icc a b) :=
  continuousOn_const.mul (w.cont.rpow_const (fun _ _ => Or.inr (sub_nonneg.mpr hs.le)))

theorem Clock.potentialRate (w : Clock μ a b c) (hs : s < 1) (hk : 0 ≤ K)
    (t : ℝ) (ht : t ∈ Ico a b) :
    ∃ d : ℝ, HasDerivWithinAt (fun x => potential s K c (μ x)) d (Ici t) t ∧
      d ≤ -(K * μ t ^ (-s)) := by
  obtain ⟨d, hd, hdc⟩ := w.falls t ht
  have hm := w.pos t (Ico_subset_Icc_self ht)
  have h1 := sub_pos.mpr hs
  have hc := w.rate
  have hpow : HasDerivWithinAt (fun x => μ x ^ (1-s)) (d * (1-s) * μ t ^ ((1-s)-1)) (Ici t) t :=
    hd.rpow_const (Or.inl hm.ne')
  refine ⟨_, hpow.const_mul (K / (c * (1-s))), ?_⟩
  rw [show 1 - s - 1 = -s by ring]
  calc
    _ ≤ K / (c * (1-s)) * (-c * (1-s) * μ t ^ (-s)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdc h1.le)
          (Real.rpow_nonneg hm.le _)) (div_nonneg hk (mul_pos hc h1).le)
    _ = _ := by field_simp; ring

/-- Additive form. This also bounds increments of derivatives that lose a power of μ. -/
theorem additive (w : Clock μ a b c) (hs : s < 1) (hk : 0 ≤ K)
    (hu : ContinuousOn u (Icc a b))
    (hdu : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt u d (Ici t) t ∧
      d ≤ K * μ t ^ (-s)) :
    u b - u a ≤ potential s K c (μ a) - potential s K c (μ b) := by
  have hdec := nonincrease w.ordered (hu.add (w.continuousPotential hs K)) (by
    intro t ht
    obtain ⟨d, hd, h⟩ := hdu t ht
    obtain ⟨v, hv, h'⟩ := w.potentialRate hs hk t ht
    exact ⟨_, hd.add hv, by linarith⟩)
  change u b + potential s K c (μ b) ≤ u a + potential s K c (μ a) at hdec
  linarith

/-- Multiplicative form. This uses only the scalar differential inequality for E. -/
theorem gronwall (w : Clock μ a b c) (hs : s < 1) (hk : 0 ≤ K)
    (hu : ContinuousOn u (Icc a b)) (hp : ∀ t ∈ Icc a b, 0 ≤ u t)
    (hdu : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt u d (Ici t) t ∧
      d ≤ K * μ t ^ (-s) * u t) :
    u b ≤ Real.exp (K / (c * (1-s))) * u a := by
  have hdec := nonincrease w.ordered ((w.continuousPotential hs K).rexp.mul hu) (by
    intro t ht
    obtain ⟨d, hd, h⟩ := hdu t ht
    obtain ⟨v, hv, h'⟩ := w.potentialRate hs hk t ht
    refine ⟨_, hv.exp.mul hd, ?_⟩
    have hsign : v * u t + d ≤ 0 := by
      linarith [mul_le_mul_of_nonneg_right h' (hp t (Ico_subset_Icc_self ht))]
    rw [mul_assoc, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hsign)
  obtain ⟨h0, h1⟩ := w.bounds hs hk
  calc
    u b ≤ Real.exp (potential s K c (μ b)) * u b :=
      le_mul_of_one_le_left (hp b ⟨w.ordered,le_rfl⟩) (Real.one_le_exp h0)
    _ ≤ Real.exp (potential s K c (μ a)) * u a := hdec
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h1) (hp a ⟨le_rfl,w.ordered⟩)

/-- (11.1) from (10.6), including the initial energy and the inhomogeneous term. -/
theorem uniform (w : Clock μ a b c) (hk : 0 ≤ K) {ε C : ℝ}
    (hE : ContinuousOn E (Icc a b)) (hpos : ∀ t ∈ Icc a b, 0 ≤ E t)
    (hstart : E a ≤ C * ε^2)
    (hE' : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt E d (Ici t) t ∧
      d ≤ K * μ t ^ (-(9 : ℝ) / 10) * (E t + ε^2)) :
    E b + ε^2 ≤ Real.exp (10 * K / c) * (C+1) * ε^2 := by
  have hu : ContinuousOn (fun t => E t + ε^2) (Icc a b) := hE.add continuousOn_const
  have hg := gronwall w (s := (9:ℝ)/10) (by norm_num) hk hu
    (fun t ht => add_nonneg (hpos t ht) (sq_nonneg ε)) (by
      intro t ht
      obtain ⟨d, hd, h⟩ := hE' t ht
      exact ⟨d, hd.add_const _, by simpa only [neg_div] using h⟩)
  rw [show K / (c * (1 - (9:ℝ)/10)) = 10 * K / c by
    have := w.rate; field_simp; ring] at hg
  rw [mul_assoc]
  exact hg.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_nonneg _))

/-- Step used to recover the low-order unweighted graph from a half-power loss. -/
theorem lowOrder (w : Clock μ a b c) (hk : 0 ≤ K)
    (hu : ContinuousOn u (Icc a b))
    (hdu : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt u d (Ici t) t ∧
      |d| ≤ K * μ t ^ (-(1 : ℝ) / 2)) :
    |u b - u a| ≤ 2*K/c := by
  have hs : (1:ℝ)/2 < 1 := by norm_num
  have h₁ := additive w hs hk hu (by
    intro t ht
    obtain ⟨d,hd,h⟩ := hdu t ht
    exact ⟨d,hd,by simpa only [neg_div] using (le_abs_self d).trans h⟩)
  have h₂ := additive w hs hk hu.neg (by
    intro t ht
    obtain ⟨d,hd,h⟩ := hdu t ht
    exact ⟨-d,hd.neg,by simpa only [neg_div] using (neg_le_abs d).trans h⟩)
  change -u b - -u a ≤ _ at h₂
  obtain ⟨hn,hb⟩ := w.bounds hs hk
  rw [show K / (c * (1 - (1:ℝ)/2)) = 2*K/c by
    have := w.rate; field_simp; ring] at hb
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end Cusp.Time
end


/-! ## Hierarchy -/

/-!
# From the two differential inequalities to (11.1)

This statement takes the high and low estimates *before* absorption as input.
The top-order energy is the sum of a finite family. The derivative assumptions
only concern this sum and the lower part. The constant in the conclusion has
no dependence on the final minimum spacing.
-/

namespace Cusp.Hierarchy
open Set

/-- The initial normalization propagates by the right derivative bound. -/
theorem clock_le_one {μ : ℝ → ℝ} {a b c t : ℝ}
    (h : Time.Clock μ a b c) (ht : t ∈ Icc a b) : μ t ≤ 1 := by
  have mono : μ t ≤ μ a := by
    apply Time.nonincrease ht.1 (h.cont.mono (Icc_subset_Icc_right ht.2))
    intro v hv
    obtain ⟨q,hq,hq'⟩ := h.falls v ⟨hv.1,lt_of_lt_of_le hv.2 ht.2⟩
    exact ⟨q,hq,hq'.trans (neg_nonpos.mpr h.rate.le)⟩
  exact mono.trans h.initial

/-- The two pre-absorption bounds, derivative splitting and finite-index norm
comparison imply an explicit uniform bound for the full norm F. -/
theorem uniform_from_two_estimates
    {ι : Type*} (S : Finset ι) (p : ι → ℝ) (e : ℝ → ι → ℝ)
    (low F μ : ℝ → ℝ)
    {d : ℕ} {N Cstar a b c c₀ cM D M radius L ζ ν δ ε A B K C : ℝ}
    (param : Closure.Admissible c₀ cM D M radius L ζ ν δ)
    (hc₀ : 0 < c₀)
    (hw : Time.Clock μ a b c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hp : ∀ i ∈ S, p i ≤ N)
    (hN : 6/5 * Weights.s₀ d + Cstar + 1 < 3/20 * N)
    (he : ∀ t ∈ Icc a b, ∀ i ∈ S, 0 ≤ e t i)
    (hl : ∀ t ∈ Icc a b, 0 ≤ low t)
    (hcont : ContinuousOn (fun t => (∑ i ∈ S, e t i) + low t) (Icc a b))
    (hstart : (∑ i ∈ S, e a i) + low a ≤ C * ε^2)
    (hcmp : ∀ t ∈ Icc a b, F t ^ 2 ≤ K * ((∑ i ∈ S, e t i) + low t + ε^2))
    (hd : ∀ t ∈ Ico a b, ∃ H' L' w X Y : ℝ,
      HasDerivWithinAt (fun u => ∑ i ∈ S, e u i) H' (Ici t) t ∧
      HasDerivWithinAt low L' (Ici t) t ∧ 0 ≤ w ∧
      H' ≤ -2 * w * (∑ i ∈ S,
          (Weights.b (Weights.s₀ d) N (p i) - (1 + 1/20) * p i - Cstar) * e t i)
          + A * (μ t ^ (-(4:ℝ)/5) * F t ^ 2 + ε^2) ∧
      L' ≤ (-c₀ + 2*ζ + D*ν*δ) * Y^2 + (-ν*cM + L + D*ν*δ) * X^2
          + B * (μ t ^ (-(9:ℝ)/10) * F t ^ 2 + ε^2)) :
    F b ^ 2 ≤ K * (Real.exp (10 * ((A+B)*(K+1)) / c) * (C+1) * ε^2) := by
  let E (t : ℝ) := (∑ i ∈ S, e t i) + low t
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ E t :=
    add_nonneg (Finset.sum_nonneg (he t ht)) (hl t ht)
  have hcoef : 0 ≤ (A+B)*(K+1) := mul_nonneg (add_nonneg hA hB) (by linarith)
  have hb (i : ι) (_hi : i ∈ S) :
      9/10 * N + 3/10 * p i - 6/5 * Weights.s₀ d ≤ Weights.b (Weights.s₀ d) N (p i) :=
    Weights.b_ge_raw _ _ _
  have bound := Time.uniform (E := E) hw hcoef hcont hpos hstart (by
    intro t ht
    obtain ⟨H',L',w,X,Y,dH,dL,hw',hh,hlo⟩ := hd t ht
    have hi : t ∈ Icc a b := Ico_subset_Icc_self ht
    have hfull := Closure.closed_estimate S (e t) (fun i => Weights.b (Weights.s₀ d) N (p i)) p
      param (he t hi) hp hb hN hw' (hw.pos t hi) (clock_le_one hw hi) (hpos t hi)
      hA hB (hcmp t hi) hh hlo
    refine ⟨H'+L',dH.add dL, le_trans ?_ hfull⟩
    exact le_trans (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg (by norm_num) hw') (Finset.sum_nonneg (he t hi))))
      (le_add_of_nonneg_right (mul_nonneg
        (le_min (by positivity) zero_le_one) (add_nonneg (sq_nonneg X) (sq_nonneg Y)))))
  exact (hcmp b (right_mem_Icc.mpr hw.ordered)).trans (mul_le_mul_of_nonneg_left bound hK)

/-- Strict improvement of the norm bootstrap under a quantitative smallness condition. -/
theorem improve {F ε R : ℝ} (bound : F^2 ≤ R * ε^2)
    (small : R * ε^2 ≤ 1/4) : |F| ≤ 1/2 := by
  have sq : |F|^2 ≤ 1/4 := by simpa only [sq_abs] using bound.trans small
  nlinarith [abs_nonneg F]

end Cusp.Hierarchy


/-! ## Formation -/

/-!
# Passing from spacing estimates to the first singular time
Section 11 of Cusps in Any Dimension, (11.3), (1.9) and (1.10).

The label type may contain both the longitudinal and transverse coordinates.
No uniqueness or regular motion of a minimizing point is assumed.
-/

noncomputable section
namespace Cusp.Formation
open Set
variable {X : Type*} {J : ℝ → X → ℝ} {T Tstar t c C μ δ : ℝ}

/-- The endpoint spacing is nonnegative everywhere and vanishes somewhere. -/
structure FirstZero (J : ℝ → X → ℝ) (T : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ J T x
  contact : ∃ x, J T x = 0

/-- The plane comparison uses j⋆(a)+(T⋆−T)r(a), with r = −λ'. -/
structure Comparison (J : ℝ → X → ℝ) (T Tstar c δ : ℝ) (j r : X → ℝ) : Prop where
  rate : 0 < c
  err : 0 ≤ δ
  jpos : ∀ x, 0 ≤ j x
  center : ∃ x, j x = 0
  slope : ∀ x, c ≤ r x
  close : ∀ x, |J T x - (j x + (Tstar - T) * r x)| ≤ δ

/-- The upper bound only needs nonnegativity and a comparison at the *reference* center. -/
theorem time_upper {j r : X → ℝ} (cmp : Comparison J T Tstar c δ j r)
    (h : ∀ x, 0 ≤ J T x) : T - Tstar ≤ δ/c := by
  obtain ⟨x,hx⟩ := cmp.center
  apply (le_div_iff₀ cmp.rate).mpr
  rcases le_total T Tstar with ht|ht
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) cmp.rate.le).trans cmp.err
  · have he := (abs_le.mp (cmp.close x)).2
    have hs := mul_le_mul_of_nonneg_left (cmp.slope x) (sub_nonneg.mpr ht)
    linarith [h x]

/-- The lower bound uses the *perturbed* point of first contact. -/
theorem time_lower {j r : X → ℝ} (cmp : Comparison J T Tstar c δ j r)
    (h : ∃ x, J T x = 0) : Tstar - T ≤ δ/c := by
  obtain ⟨x,hx⟩ := h
  apply (le_div_iff₀ cmp.rate).mpr
  rcases le_total Tstar T with ht|ht
  · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) cmp.rate.le).trans cmp.err
  · have he := (abs_le.mp (cmp.close x)).1
    have hs := mul_le_mul_of_nonneg_left (cmp.slope x) (sub_nonneg.mpr ht)
    linarith [cmp.jpos x]

theorem time_error {j r : X → ℝ} (cmp : Comparison J T Tstar c δ j r)
    (hz : FirstZero J T) : |T - Tstar| ≤ δ/c :=
  abs_le.mpr ⟨by linarith [time_lower cmp hz.contact], time_upper cmp hz.nonneg⟩

/-- In particular the prescribed right endpoint of the comparison window
cannot be reached with nonnegative spacing. -/
theorem window_exit {j r : X → ℝ} (cmp : Comparison J T Tstar c δ j r)
    (h : ∀ x, 0 ≤ J T x) {τ : ℝ} (small : δ < c * τ) : T < Tstar + τ := by
  have hlt : δ/c < τ := (div_lt_iff₀ cmp.rate).mpr (by linarith)
  linarith [time_upper cmp h]

/-- The derivative bounds are in time at fixed label, only before T. -/
structure Compression (J : ℝ → X → ℝ) (t T c C : ℝ) : Prop where
  before : t < T
  pos : 0 < c
  upper : c ≤ C
  cont : ∀ x, ContinuousOn (fun u => J u x) (Icc t T)
  rate : ∀ x, ∀ s ∈ Ico t T, ∃ d, HasDerivWithinAt (fun u => J u x) d (Ici s) s ∧
    c ≤ -d ∧ -d ≤ C

/-- Fence J on both sides by affine functions issuing from its value at t. -/
theorem spacing_at (h : Compression J t T c C) (x : X) :
    J T x + c * (T - t) ≤ J t x ∧ J t x ≤ J T x + C * (T - t) := by
  let B (k u : ℝ) := J t x - k * (u-t)
  have slope (k u : ℝ) : HasDerivAt (B k) (-k) u := by
    simpa [B] using ((((hasDerivAt_id' u).sub_const t).const_mul k).const_sub (J t x))
  have cont (k : ℝ) : ContinuousOn (B k) (Icc t T) :=
    fun s _ => (slope k s).continuousAt.continuousWithinAt
  classical
  let D (s : ℝ) := if hs : s ∈ Ico t T then (h.rate x s hs).choose else 0
  have facts (s : ℝ) (hs : s ∈ Ico t T) :
      HasDerivWithinAt (fun u => J u x) (D s) (Ici s) s ∧ c ≤ -D s ∧ -D s ≤ C := by
    simpa only [D, dif_pos hs] using (h.rate x s hs).choose_spec
  have hh : J T x ≤ B c T :=
    image_le_of_deriv_right_le_deriv_boundary (f' := D) (B' := fun _ => -c)
      (h.cont x) (fun s hs => (facts s hs).1) (by simp [B]) (cont c)
      (fun s _ => (slope c s).hasDerivWithinAt)
      (fun s hs => by change D s ≤ -c; linarith only [(facts s hs).2.1]) (right_mem_Icc.mpr h.before.le)
  have hl : B C T ≤ J T x :=
    image_le_of_deriv_right_le_deriv_boundary (B' := D) (f' := fun _ => -C)
      (cont C) (fun s _ => (slope C s).hasDerivWithinAt) (by simp [B])
      (h.cont x) (fun s hs => (facts s hs).1)
      (fun s hs => by change -C ≤ D s; linarith only [(facts s hs).2.2]) (right_mem_Icc.mpr h.before.le)
  unfold B at hh hl
  constructor <;> linarith

/-- No differentiation of a minimum is needed here. -/
theorem min_spacing (h : Compression J t T c C) (hz : FirstZero J T)
    (hm : IsLeast (Set.range (J t)) μ) :
    c * (T-t) ≤ μ ∧ μ ≤ C * (T-t) := by
  obtain ⟨x,hx⟩ := hm.1
  obtain ⟨z,hz0⟩ := hz.contact
  constructor
  · linarith [(spacing_at h x).1, hz.nonneg x]
  · have hmin : μ ≤ J t z := hm.2 ⟨z,rfl⟩
    linarith [(spacing_at h z).2]

/-- The minimum is positive at every earlier regular time. -/
theorem all_positive (h : Compression J t T c C) (hz : FirstZero J T) (x : X) :
    0 < J t x := by
  exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (hz.nonneg x)
    (mul_pos h.pos (sub_pos.mpr h.before))) (spacing_at h x).1

/-- Gradient rate with explicit constants, using the two estimates of the chart.
Here G is the physical supremum and L is the Euclidean norm of the label row. -/
theorem gradient_rate (h : Compression J t T c C) (hz : FirstZero J T)
    (hm : IsLeast (Set.range (J t)) μ) {L G A H : ℝ} (hL : 0 < L)
    (hA : 0 ≤ A) (hH : T-t ≤ H)
    (hlower : 1 / (L * μ) ≤ G) (hupper : G ≤ A * (1 + 1 / μ)) :
    (1 / (L*C)) / (T-t) ≤ G ∧ G ≤ (A * (H + 1/c)) / (T-t) := by
  obtain ⟨hl,hu⟩ := min_spacing h hz hm
  have ht := sub_pos.mpr h.before
  have hp := h.pos
  have hm0 := (mul_pos hp ht).trans_le hl
  constructor
  · rw [div_div]
    exact le_trans (one_div_le_one_div_of_le (mul_pos hL hm0)
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu hL.le)) hlower
  · have ha := one_div_le_one_div_of_le (mul_pos hp ht) hl
    have ho : 1 ≤ H/(T-t) := (le_div_iff₀ ht).mpr (by simpa using hH)
    calc
      G ≤ A * (1 + 1 / μ) := hupper
      _ ≤ A * (H / (T-t) + 1 / (c * (T-t))) := mul_le_mul_of_nonneg_left (add_le_add ho ha) hA
      _ = _ := by field_simp; ring

end Cusp.Formation
end


/-! ## Trace -/

namespace Cusp.Trace

noncomputable section
open Set Filter Topology

/-! Section 12. We use the derivative of the cubic primitive to compare
increments of a general position map with integrals of quadratic spacing.
The hypotheses may be restricted to a single closed interval of labels. -/

/-- Exact midpoint decomposition of the primitive increment. -/
theorem midpoint_decomposition (a b A : ℝ) :
    ((b - A)^3 - (a - A)^3) / 3 =
      (b-a)^3 / 12 + (b-a) * ((a+b)/2 - A)^2 := by
  ring

variable {Φ J : ℝ → ℝ} {D : Set ℝ} {a b A c C : ℝ}

/-- Integration of a pointwise differential inequality by monotonicity.
The coefficient is allowed to be negative, for the upper estimate. -/
theorem primitive_comparison (hD : Convex ℝ D)
    (hΦ : ∀ t ∈ D, HasDerivAt Φ (J t) t)
    (hJ : ∀ t ∈ D, c * (t - A)^2 ≤ J t)
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    c * (((b - A)^3 - (a - A)^3) / 3) ≤ Φ b - Φ a := by
  let f : ℝ → ℝ := fun t => Φ t - c * (t - A)^3 / 3
  have hd (t : ℝ) (ht : t ∈ D) : HasDerivAt f (J t - c * (t - A)^2) t := by
    have h := ((((hasDerivAt_id' t).sub_const A).pow 3).const_mul c).div_const 3
    convert (hΦ t ht).sub h using 1
    norm_num
    ring
  have hm : MonotoneOn f D := by
    apply monotoneOn_of_deriv_nonneg hD
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hd t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hJ t (interior_subset ht))
  have h := hm ha hb hab
  dsimp [f] at h
  linarith only [h]

/-- Equation (12.4), including the exact constant on arbitrary intervals. -/
theorem cubic_spacing (hD : Convex ℝ D)
    (hΦ : ∀ t ∈ D, HasDerivAt Φ (J t) t)
    (hJ : ∀ t ∈ D, c * (t - A)^2 ≤ J t) (hc : 0 ≤ c)
    (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) :
    c / 12 * (b-a)^3 ≤ Φ b - Φ a := by
  have h := primitive_comparison hD hΦ hJ ha hb hab
  rw [midpoint_decomposition] at h
  have hs := mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hab)
    (sq_nonneg ((a+b)/2 - A)))
  linarith only [h, hs]

theorem strict_position (hD : Convex ℝ D)
    (hΦ : ∀ t ∈ D, HasDerivAt Φ (J t) t)
    (hJ : ∀ t ∈ D, c * (t - A)^2 ≤ J t) (hc : 0 < c) :
    StrictMonoOn Φ D := by
  intro a ha b hb hab
  have hp := pow_pos (sub_pos.mpr hab) 3
  apply sub_pos.mp
  exact lt_of_lt_of_le (mul_pos (by positivity : 0 < c / 12) hp)
    (cubic_spacing hD hΦ hJ hc.le ha hb hab.le)

/-- Cubic comparison centered at a first label. -/
theorem centered_spacing (hD : Convex ℝ D)
    (hΦ : ∀ t ∈ D, HasDerivAt Φ (J t) t)
    (hl : ∀ t ∈ D, c * (t-A)^2 ≤ J t)
    (hu : ∀ t ∈ D, J t ≤ C * (t-A)^2)
    (hc : 0 ≤ c) (hA : A ∈ D) (hb : b ∈ D) :
    c / 3 * |b-A|^3 ≤ |Φ b - Φ A| ∧ |Φ b - Φ A| ≤ C / 3 * |b-A|^3 := by
  have hneg (t : ℝ) (ht : t ∈ D) : -C * (t-A)^2 ≤ -J t := by
    rw [neg_mul]
    exact neg_le_neg (hu t ht)
  have hd (t : ℝ) (ht : t ∈ D) : HasDerivAt (fun u => -Φ u) (-J t) t :=
    (hΦ t ht).neg
  rcases le_total A b with hab | hab
  · have hs := cubic_spacing hD hΦ hl hc hA hb hab
    rw [abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg ((mul_nonneg (div_nonneg hc (by norm_num))
          (pow_nonneg (sub_nonneg.mpr hab) 3)).trans hs)]
    have h₁ := primitive_comparison hD hΦ hl hA hb hab
    have h₂ := primitive_comparison hD hd hneg hA hb hab
    constructor <;> linarith only [h₁, h₂]
  · have hs := cubic_spacing hD hΦ hl hc hb hA hab
    rw [abs_sub_comm b A, abs_sub_comm (Φ b) (Φ A),
        abs_of_nonneg (sub_nonneg.mpr hab),
        abs_of_nonneg ((mul_nonneg (div_nonneg hc (by norm_num))
          (pow_nonneg (sub_nonneg.mpr hab) 3)).trans hs)]
    have h₁ := primitive_comparison hD hΦ hl hb hA hab
    have h₂ := primitive_comparison hD hd hneg hb hA hab
    constructor <;> linarith only [h₁, h₂]

theorem cube_to_third {x y : ℝ} (hx : 0 ≤ x) (h : x^3 ≤ y) :
    x ≤ y ^ (1/3 : ℝ) := by
  have he : (x^3) ^ (1/3 : ℝ) = x := by
    simpa using (Real.pow_rpow_inv_natCast hx (by decide : (3 : ℕ) ≠ 0))
  exact he.symm.trans_le (Real.rpow_le_rpow (pow_nonneg hx 3) h (by norm_num))

/-- A change of fiber is allowed. The error E accounts for the motion
of the second label between the two graphs, at fixed label. -/
theorem joint_inverse (hD : Convex ℝ D)
    (hΦ : ∀ t ∈ D, HasDerivAt Φ (J t) t)
    (hJ : ∀ t ∈ D, c * (t - A)^2 ≤ J t) (hc : 0 < c)
    (ha : a ∈ D) (hb : b ∈ D) {x₂ E : ℝ} (he : |x₂ - Φ b| ≤ E) :
    |a-b| ≤ ((|Φ a - x₂| + E) / (c / 12)) ^ (1/3 : ℝ) := by
  apply cube_to_third (abs_nonneg _)
  apply (le_div_iff₀' (by positivity : 0 < c / 12)).mpr
  have hl : c / 12 * |a-b|^3 ≤ |Φ a - Φ b| := by
    rcases le_total b a with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (cubic_spacing hD hΦ hJ hc.le hb ha h).trans (le_abs_self _)
    · rw [abs_sub_comm a b, abs_sub_comm (Φ a) (Φ b), abs_of_nonneg (sub_nonneg.mpr h)]
      exact (cubic_spacing hD hΦ hJ hc.le ha hb h).trans (le_abs_self _)
  exact hl.trans ((abs_sub_le (Φ a) x₂ (Φ b)).trans (add_le_add le_rfl he))


/-- Signed real cube root, including negative physical displacements. -/
def cubeRoot (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1/3 : ℝ) else -((-x) ^ (1/3 : ℝ))

theorem cubeRoot_cube (x : ℝ) : (cubeRoot x)^3 = x := by
  have aux (y : ℝ) (hy : 0 ≤ y) : (y ^ (1/3 : ℝ))^3 = y := by
    simpa using (Real.rpow_inv_natCast_pow hy (by decide : (3 : ℕ) ≠ 0))
  unfold cubeRoot
  split
  · exact aux _ (by assumption)
  · have e := aux (-x) (by linarith)
    linarith only [e]

/-- Quantitative inversion of a cubic with a fourth order remainder.
Here k is the coefficient J_aa / 6 in the manuscript. -/
theorem inverse_remainder {z h k M : ℝ} (hk : 0 < k)
    (herr : |h - k * z^3| ≤ M * z^4) :
    |z - cubeRoot (h / k)| ≤ (2 * M / k) * z^2 := by
  let w := cubeRoot (h / k)
  have hw : k * w^3 = h := by
    dsimp [w]
    rw [cubeRoot_cube, mul_div_cancel₀ h hk.ne']
  by_cases hz : z = 0
  · subst z
    simp at herr
    simp [herr, cubeRoot]
  have hq : z^2 ≤ 2 * (z^2 + z*w + w^2) := by
    linarith only [sq_nonneg (z+w), sq_nonneg w]
  have hq' : 0 ≤ z^2 + z*w + w^2 := by linarith only [hq, sq_nonneg z]
  have he : |z-w| * (z^2 + z*w + w^2) * k ≤ M * z^4 := by
    rw [← abs_of_nonneg hq', ← abs_of_pos hk, ← abs_mul, ← abs_mul,
        show (z-w) * (z^2 + z*w + w^2) * k = -(h - k * z^3) by linarith only [hw],
        abs_neg]
    exact herr
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero hz)
  apply le_of_mul_le_mul_right _ hk
  have hmul := mul_le_mul_of_nonneg_left hq (mul_nonneg (abs_nonneg (z-w)) hk.le)
  change |z-w| * z^2 * k ≤ _
  calc
    _ ≤ 2 * M * z^4 := by linarith only [hmul, he]
    _ = _ := by field_simp; ring

/-- In any real normed state space the inverse estimate transports a linear
state increment with quadratic error to the physical cube-root profile. -/
theorem cusp_expansion {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z h k M B : ℝ} {u R : V} (hk : 0 < k)
    (herr : |h - k * z^3| ≤ M * z^4)
    (hu : ‖u - z • R‖ ≤ B * z^2) :
    ‖u - cubeRoot (h / k) • R‖ ≤ (B + 2 * M / k * ‖R‖) * z^2 := by
  let w := cubeRoot (h / k)
  have hi : |z-w| ≤ 2 * M / k * z^2 := inverse_remainder hk herr
  calc
    _ ≤ ‖u - z • R‖ + ‖z • R - w • R‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (u - z • R) (z • R - w • R)
    _ = ‖u - z • R‖ + |z-w| * ‖R‖ := by rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ B * z^2 + (2 * M / k * z^2) * ‖R‖ :=
      add_le_add hu (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    _ = _ := by ring



/-- Remainder expressed in the physical displacement. -/
theorem physical_cusp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {z h k M B : ℝ} {u R : V} (hk : 0 < k) (hc : 0 < c)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hl : c * |z|^3 ≤ |h|)
    (herr : |h - k * z^3| ≤ M * z^4)
    (hu : ‖u - z • R‖ ≤ B * z^2) :
    ‖u - cubeRoot (h / k) • R‖ ≤
      (B + 2 * M / k * ‖R‖) * (|h| / c) ^ (2/3 : ℝ) := by
  have hl' : |z|^3 ≤ |h|/c := (le_div_iff₀' hc).mpr hl
  have hz := cube_to_third (abs_nonneg z) hl'
  have hz₂ := pow_le_pow_left₀ (abs_nonneg z) hz 2
  rw [sq_abs, ← Real.rpow_mul_natCast (div_nonneg (abs_nonneg h) hc.le)
      (1/3 : ℝ) 2, show (1/3 : ℝ) * ((2 : ℕ) : ℝ) = 2/3 by norm_num] at hz₂
  exact (cusp_expansion hk herr hu).trans (mul_le_mul_of_nonneg_left hz₂ (by positivity))


/-- Every exponent above one third fails on every one-sided label
neighborhood, even for the scalar observable equal to the label. -/
theorem sharp_exponent {r K α : ℝ}
    (hr : 0 < r) (hK : 0 < K) (hC : 0 < C) (hα : 1/3 < α)
    (hupper : ∀ z : ℝ, 0 < z → z < r → |Φ (A+z) - Φ A| ≤ C * z^3) :
    ∃ z : ℝ, 0 < z ∧ z < r ∧ K * |Φ (A+z) - Φ A| ^ α < z := by
  let β := 3*α-1
  let L := K * C ^ α
  have hβ : 0 < β := by dsimp [β]; linarith
  have hL : 0 < L := mul_pos hK (Real.rpow_pos_of_pos hC _)
  have hp : 0 < (1/L) ^ β⁻¹ := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨z, hz, hz'⟩ := exists_between (lt_min hr hp)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp hz'
  have hsm := Real.rpow_lt_rpow hz.le h2 hβ
  rw [Real.rpow_inv_rpow (show 0 ≤ 1/L by positivity) hβ.ne'] at hsm
  have hs : L * z ^ β < 1 := (lt_div_iff₀' hL).mp hsm
  refine ⟨z, hz, h1, ?_⟩
  have ha : 0 ≤ α := by linarith
  calc
    K * |Φ (A+z) - Φ A| ^ α ≤ K * (C * z^3) ^ α :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) (hupper z hz h1) ha) hK.le
    _ = L * z ^ β * z := by
      have he : (z^3) ^ α = z ^ β * z := by
        rw [← Real.rpow_natCast_mul hz.le (3 : ℕ) α,
            show ((3 : ℕ) : ℝ) * α = β + 1 by dsimp [β]; ring,
            Real.rpow_add hz, Real.rpow_one]
      rw [Real.mul_rpow hC.le (pow_nonneg hz.le 3), he]
      dsimp [L]
      ring
    _ < z := by simpa using mul_lt_mul_of_pos_right hs hz

end
end Cusp.Trace


/-! ## Response -/

/-!
# First variation of the first time, Section 13

This file treats the scalar estimates following the regular comparison.
The type Y indexes transverse fibers. We use points attaining the minima,
so the argument neither selects a unique fiber nor differentiates it.
The constant c is the positive compression rate −λ'(0).
-/

namespace Cusp.Response

variable {Y : Type*}

/-- Passing from a fixed regular time t to two endpoints. The three
bounds are the time increment of the spacing, the regular quadratic
error, and the time increment of the linear response, respectively. -/
theorem endpoint_error
    {B Bₜ Rₜ R : Y → ℝ} {C Cₜ L e t T T₀ : ℝ}
    (hC : 0 ≤ C) (he : 0 ≤ e) (hT : T - T₀ ≤ L * e)
    (hB : ∀ y, |B y - Bₜ y| ≤ C * (T - t) * e)
    (hreg : ∀ y, |Bₜ y - Rₜ y| ≤ Cₜ * e ^ 2)
    (hR : ∀ y, |Rₜ y - R y| ≤ C * (T₀ - t) * e) (y : Y) :
    |B y - R y| ≤ 2 * C * (T₀ - t) * e + (Cₜ + C * L) * e ^ 2 := by
  have htime := mul_le_mul_of_nonneg_left hT (mul_nonneg hC he)
  linarith only [abs_sub_le (B y) (Bₜ y) (R y),
    abs_sub_le (Bₜ y) (Rₜ y) (R y), hB y, hreg y, hR y, htime]

/-- A quadratic lower support of J at zero and a slope bound D suffice
to bound the cost of replacing the central label by a minimizing label.
Only the segment up to that label is relevant. -/
theorem longitudinal_cost
    {J : ℝ → ℝ} {A slope κ D : ℝ} (hκ : 0 < κ)
    (hD : |slope| ≤ D) (hmin : J A ≤ J 0)
    (hlower : J 0 + slope * A + κ * A ^ 2 ≤ J A) :
    |J A - J 0| ≤ D ^ 2 / (4 * κ) := by
  have hpos : 0 < 4 * κ := by linarith
  have hsq : slope ^ 2 ≤ D ^ 2 := sq_le_sq.mpr (hD.trans (le_abs_self _))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmin)]
  apply (le_div_iff₀ hpos).mpr
  linarith only [mul_le_mul_of_nonneg_left hlower hpos.le, hsq,
    sq_nonneg (slope + 2 * κ * A)]

/-- Two different minimizing fibers are allowed. -/
theorem minimum_lipschitz
    {f g : Y → ℝ} {u v : Y} {E : ℝ}
    (hu : ∀ y, f u ≤ f y) (hv : ∀ y, g v ≤ g y)
    (h : ∀ y, |f y - g y| ≤ E) : |f u - g v| ≤ E := by
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [hu v, (abs_sub_le_iff.mp (h v)).1]
  · linarith only [hv u, (abs_sub_le_iff.mp (h u)).2]

/-- In the affine approximation R(y) − c (T − T₀), the time term is
constant across the fibers. The first zero determines this constant
with error E, and subtracting it costs at most a second E. -/
theorem first_time_and_value
    {m R : Y → ℝ} {b u : Y} {c T T₀ E : ℝ}
    (hc : 0 < c) (hm : ∀ y, 0 ≤ m y) (hb : m b = 0)
    (hu : ∀ y, R u ≤ R y)
    (h : ∀ y, |m y - (R y - c * (T - T₀))| ≤ E) :
    |T - T₀ - R u / c| ≤ E / c ∧
    ∀ y, |m y - (R y - R u)| ≤ 2 * E := by
  have hmin := minimum_lipschitz (u := b) (v := u)
    (f := m) (g := fun y => R y - c * (T - T₀)) (fun y => hb.le.trans (hm y))
    (fun y => sub_le_sub (hu y) le_rfl) h
  rw [hb] at hmin
  have ha : |(T - T₀) * c - R u| ≤ E := by
    rw [show (T - T₀) * c - R u = 0 - (R u - c * (T - T₀)) by ring]
    exact hmin
  constructor
  · have heq : T - T₀ - R u / c = ((T - T₀) * c - R u) / c := by
      rw [sub_div, mul_div_cancel_right₀ _ hc.ne']
    rw [heq, abs_div, abs_of_pos hc]
    exact div_le_div_of_nonneg_right ha hc.le
  · intro y
    obtain ⟨h₁, h₂⟩ := abs_le.mp ha
    obtain ⟨h₃, h₄⟩ := abs_le.mp (h y)
    exact abs_le.mpr ⟨by linarith only [h₂, h₃], by linarith only [h₁, h₄]⟩

/-- Combine both minimizations for terminal spacing J(a,y). The
hypotheses involve its value and a lower quadratic support at a=0.
In particular if E is little-o of the data size and D is of its order,
both displayed errors are little-o of that size. -/
theorem terminal_spacing
    {J : ℝ → Y → ℝ} {A slope R : Y → ℝ} {b u : Y}
    {c κ T T₀ E D : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (hD : ∀ y, |slope y| ≤ D)
    (hlower : ∀ y, J 0 y + slope y * A y + κ * (A y) ^ 2 ≤ J (A y) y)
    (hmin : ∀ y, J (A y) y ≤ J 0 y)
    (hm : ∀ y, 0 ≤ J (A y) y) (hb : J (A b) b = 0)
    (hu : ∀ y, R u ≤ R y)
    (h : ∀ y, |J 0 y - (R y - c * (T - T₀))| ≤ E) :
    |T - T₀ - R u / c| ≤ (E + D ^ 2 / (4 * κ)) / c ∧
    ∀ y, |J (A y) y - (R y - R u)| ≤ 2 * (E + D ^ 2 / (4 * κ)) := by
  apply first_time_and_value (m := fun y => J (A y) y) hc hm hb hu
  intro y
  have hcost := longitudinal_cost (J := fun a => J a y) hκ (hD y) (hmin y) (hlower y)
  exact (abs_sub_le _ (J 0 y) _).trans
    ((add_le_add hcost (h y)).trans_eq (add_comm _ _))

/-- The minimizing response switches from the lower to the upper
extremum when the perturbation parameter becomes negative. -/
theorem signed_response
    {m L : Y → ℝ} {b u v : Y} {c T T₀ E δ : ℝ}
    (hc : 0 < c) (hm : ∀ y, 0 ≤ m y) (hb : m b = 0)
    (hu : ∀ y, L u ≤ L y) (hv : ∀ y, L y ≤ L v)
    (h : ∀ y, |m y - (δ * L y - c * (T - T₀))| ≤ E) :
    let q := if 0 ≤ δ then u else v
    |T - T₀ - δ * L q / c| ≤ E / c ∧
    ∀ y, |m y - (δ * L y - δ * L q)| ≤ 2 * E := by
  let q := if 0 ≤ δ then u else v
  have hq : ∀ y, δ * L q ≤ δ * L y := by
    intro y
    dsimp only [q]
    split
    next hp => exact mul_le_mul_of_nonneg_left (hu y) hp
    next hn => exact mul_le_mul_of_nonpos_left (hv y) (le_of_not_ge hn)
  exact first_time_and_value (R := fun y => δ * L y) (u := q) hc hm hb hq h

open Filter Topology in
/-- A nonconstant directional response prevents differentiability even
on a line. The hypothesis is a uniform little-o bound for the spacing
on the terminal fibers, with no differentiability assumption on T. -/
theorem not_hasDerivAt_of_response
    {T : ℝ → ℝ} {L : Y → ℝ} {u v : Y} {c : ℝ} (hc : 0 < c)
    (hu : ∀ y, L u ≤ L y) (hv : ∀ y, L y ≤ L v) (hgap : L u < L v)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝 (0 : ℝ),
      ∃ (m : Y → ℝ) (b : Y), (∀ y, 0 ≤ m y) ∧ m b = 0 ∧
        ∀ y, |m y - (δ * L y - c * (T δ - T 0))| ≤ ε * |δ|) (p : ℝ) :
    ¬ HasDerivAt T p 0 := by
  intro hd
  have hpos : 0 < L v / c - L u / c :=
    sub_pos.mpr (div_lt_div_of_pos_right hgap hc)
  let η := (L v / c - L u / c) / 5
  have hη : 0 < η := by dsimp [η]; linarith only [hpos]
  have hd' : ∀ᶠ δ in 𝓝 (0 : ℝ), |T δ - T 0 - δ * p| ≤ η * |δ| := by
    simpa only [zero_add, smul_eq_mul, Real.norm_eq_abs] using
      (hasDerivAt_iff_isLittleO_nhds_zero.mp hd).bound hη
  have hnear : ∀ᶠ δ in 𝓝 (0 : ℝ),
      |T δ - T 0 - δ * (L (if 0 ≤ δ then u else v) / c)| ≤ η * |δ| := by
    refine (h (η * c) (mul_pos hη hc)).mono ?_
    intro δ hδ
    obtain ⟨m, b, hm, hb, hlin⟩ := hδ
    have ht := (signed_response hc hm hb hu hv hlin).1
    rw [mul_div_assoc, show η * c * |δ| / c = η * |δ| by
      rw [mul_right_comm, mul_div_cancel_right₀ _ hc.ne']] at ht
    exact ht
  obtain ⟨r, hr, hrule⟩ := Metric.eventually_nhds_iff.mp (hd'.and hnear)
  obtain ⟨a, ha, har⟩ := exists_between hr
  have hright := hrule (y := a) (by
    simpa only [Real.dist_eq, sub_zero, abs_of_pos ha] using har)
  have hleft := hrule (y := -a) (by
    simpa only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos ha] using har)
  simp only [if_pos ha.le, abs_of_pos ha] at hright
  simp only [if_neg (not_le.mpr (neg_neg_of_pos ha)), abs_neg, abs_of_pos ha] at hleft
  have h₁ := (abs_le.mp hright.1).1
  have h₂ := (abs_le.mp hright.2).2
  have h₃ := (abs_le.mp hleft.1).1
  have h₄ := (abs_le.mp hleft.2).2
  have he : 4 * η < L v / c - L u / c := by dsimp [η]; linarith only [hpos]
  linarith only [h₁, h₂, h₃, h₄, mul_lt_mul_of_pos_left he ha]

end Cusp.Response
