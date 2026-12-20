import Exchange
import SquareRoot

/-!
# One derivative on a principal coefficient

We keep the derivative of J intact. The list α records the derivatives
on the original product. When i acts on its coefficient and the original
row differentiates in direction τ, the state is differentiated at
τ :: α.erase i. The estimates below apply before multiplication by the
count of i in α. We allow operator-valued A in the coefficient J A.
-/

namespace Cusp.Singleton

noncomputable section
open MeasureTheory Commutator Exchange Weights
open scoped ContDiff

variable {ι : Type*} [DecidableEq ι] {t i τ : ι} {α : List ι} {μ s : ℝ}

/-- A spatial derivative replaces another spatial derivative. -/
theorem space_space (hi : i ∈ α) (hit : i ≠ t) (hτ : τ ≠ t) (μ s : ℝ) :
    weight μ s t α = weight μ s t (shift i τ α) := by
  have hp := List.length_pos_of_mem hi
  have hlen : (shift i τ α).length = α.length := by
    rw [shift, List.length_cons, List.length_erase_of_mem hi]
    omega
  rw [weight, weight, hlen, shift, List.count_cons_of_ne hτ,
    List.count_erase_of_ne (Ne.symm hit)]

/-- A spatial derivative hits J in J Vₜ. The new index has one more time
derivative. The positive part in the exponent allows all orders here. -/
theorem space_time (hi : i ∈ α) (hit : i ≠ t) (hμ : 0 < μ) (h1 : μ ≤ 1) (s : ℝ) :
    weight μ s t α ≤ μ ^ (-3/10 : ℝ) * weight μ s t (shift i t α) := by
  have hl := (shift_counts hi (Ne.symm hit)).1
  rw [weight, weight, hl, shift, List.count_cons_self,
      List.count_erase_of_ne (Ne.symm hit), Nat.cast_succ]
  exact SquareRoot.shift_weight _ _ _ hμ h1

theorem space_time_top (hi : i ∈ α) (hit : i ≠ t) (hμ : 0 < μ)
    (hN : 2 ≤ 9/10 * (α.length : ℝ) - 6/5 * s) :
    weight μ s t α = μ ^ (-3/10 : ℝ) * weight μ s t (shift i t α) := by
  have hl := (shift_counts hi (Ne.symm hit)).1
  rw [weight, weight, hl, shift, List.count_cons_self,
      List.count_erase_of_ne (Ne.symm hit), Nat.cast_succ]
  unfold ρ
  rw [← Real.rpow_add hμ]
  congr 1
  linarith only [top_exchange hN (Nat.cast_nonneg (α.count t) : 0 ≤ (α.count t : ℝ))]

section Integration

variable {Ω U W : Type*} [MeasurableSpace Ω] [NormedAddCommGroup U] [NormedAddCommGroup W]
    {m : Measure Ω} {J : Ω → ℝ} {f : Ω → W} {u : Ω → U} {w q F K R : ℝ}

/-- The integrability condition prevents a nonintegrable square from
being assigned the value zero by the integral. For J = 1 this is the
ordinary spatial L² bound with the derivative weight w. -/
def Controlled (m : Measure Ω) (J : Ω → ℝ) (w F : ℝ) (u : Ω → U) : Prop :=
  Integrable (fun z => J z * ‖u z‖ ^ 2) m ∧ w * size m J u ≤ F

/-- From a pointwise product bound derive square integrability of the
output and the weighted estimate. No lower bound for F is needed. -/
theorem transfer (hJ : ∀ᵐ z ∂m, 0 ≤ J z) (hw : 0 ≤ w)
    (hR : 0 ≤ R) (hK : 0 ≤ K) (hratio : w ≤ R * q)
    (hf : AEStronglyMeasurable f m)
    (hp : ∀ᵐ z ∂m, ‖f z‖ ≤ K * Real.sqrt (J z) * ‖u z‖)
    (hu : Controlled m J q F u) :
    Controlled m (fun _ => 1) w (K * R * F) f := by
  have hs : ∀ᵐ z ∂m, ‖f z‖ ^ 2 ≤ K ^ 2 * (J z * ‖u z‖ ^ 2) := by
    filter_upwards [hJ, hp] with z hj hz
    have h := pow_le_pow_left₀ (norm_nonneg _) hz 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hj, mul_assoc] at h
    exact h
  have hi := hu.1.const_mul (K ^ 2)
  have hif : Integrable (fun z => ‖f z‖ ^ 2) m := by
    refine hi.mono' ((continuous_pow 2).comp_aestronglyMeasurable hf.norm) ?_
    filter_upwards [hs] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f z‖)]
    exact hz
  have he := integral_mono_ae hif hi hs
  rw [integral_const_mul, ← size_sq hJ u] at he
  have hu0 : 0 ≤ size m J u := Real.sqrt_nonneg _
  have hb : size m (fun _ => 1) f ≤ K * size m J u := by
    apply le_of_sq_le_sq _ (mul_nonneg hK hu0)
    rw [size_sq (Filter.Eventually.of_forall (fun _ => zero_le_one)), mul_pow]
    simpa only [one_mul] using he
  refine ⟨by simpa only [one_mul] using hif, ?_⟩
  calc
    _ ≤ w * (K * size m J u) := mul_le_mul_of_nonneg_left hb hw
    _ ≤ R * q * (K * size m J u) := mul_le_mul_of_nonneg_right hratio (mul_nonneg hK hu0)
    _ = K * R * (q * size m J u) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hK hR)

end Integration

section Directional

variable {E U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The vector-valued extension of Commutator.directional. -/
def diff (e : ι → E) (i : ι) (u : E → U) (x : E) := fderiv ℝ u x (e i)

variable {e : ι → E} {J : E → ℝ} {A : E → U →L[ℝ] V} {u : E → U}

omit [DecidableEq ι] in
theorem smooth_diff (e : ι → E) (i : ι) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (diff e i u) :=
  (contDiff_infty_iff_fderiv.mp hu).2.clm_apply contDiff_const

omit [DecidableEq ι] in
theorem smooth_mixed (e : ι → E) (α : List ι) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (mixed (diff e) α u) := by
  induction α generalizing u with
  | nil => exact hu
  | cons i l ih => exact ih (smooth_diff e i hu)

omit [DecidableEq ι] in
/-- Product rule for the actual differentiated matrix. -/
theorem product_rule (e : ι → E) (i : ι) {x : E}
    (hJ : DifferentiableAt ℝ J x) (hA : DifferentiableAt ℝ A x) :
    diff e i (fun y => J y • A y) x =
      directional e i J x • A x + J x • diff e i A x := by
  unfold diff directional
  rw [(hJ.hasFDerivAt.smul hA.hasFDerivAt).fderiv, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply, add_comm]

omit [DecidableEq ι] in
theorem product_bound (e : ι → E) (i : ι) {x : E}
    (hJ : DifferentiableAt ℝ J x) (hA : DifferentiableAt ℝ A x)
    {B C K : ℝ} (h0 : 0 ≤ J x)
    (hd : |directional e i J x| ≤ C) (ha : ‖A x‖ ≤ B) (hb : ‖diff e i A x‖ ≤ K) :
    ‖diff e i (fun y => J y • A y) x‖ ≤ C * B + J x * K := by
  rw [product_rule e i hJ hA]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_smul_le (directional e i J x) (A x))
    (norm_smul_le (J x) (diff e i A x))).trans
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0]
  exact add_le_add (mul_le_mul hd ha (norm_nonneg _) ((abs_nonneg _).trans hd))
    (mul_le_mul_of_nonneg_left hb h0)

/-- The state at the remaining list of derivatives. -/
def state (e : ι → E) (α : List ι) (i τ : ι) (u : E → U) :=
  mixed (diff e) (shift i τ α) u

/-- The actual single-coefficient product, before its integer multiplicity. -/
def term (e : ι → E) (α : List ι) (i τ : ι) (A : E → U →L[ℝ] V) (u : E → U) (x : E) :=
  diff e i A x (state e α i τ u x)

theorem smooth_term (e : ι → E) (α : List ι) (i τ : ι)
    (hA : ContDiff ℝ ∞ A) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (term e α i τ A u) :=
  (smooth_diff e i hA).clm_apply (smooth_mixed e (shift i τ α) hu)


variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {X : Ω → E}
    {B C K F : ℝ}

/-- Common data at one time slice. The derivative bound on J is supplied
separately since it differs in space and time. -/
structure Slice (m : Measure Ω) (X : Ω → E) (e : ι → E) (i : ι)
    (J : E → ℝ) (A : E → U →L[ℝ] V) (μ B K : ℝ) : Prop where
  chart : AEStronglyMeasurable X m
  spacing : ContDiff ℝ ∞ J
  matrix : ContDiff ℝ ∞ A
  range : ∀ᵐ z ∂m, μ ≤ J (X z) ∧ J (X z) ≤ 1
  bound : ∀ᵐ z ∂m, ‖A (X z)‖ ≤ B ∧ ‖diff e i A (X z)‖ ≤ K

omit [DecidableEq ι] in
theorem spacing_le_root {j : ℝ} (h0 : 0 ≤ j) (h1 : j ≤ 1) : j ≤ Real.sqrt j := by
  calc
    j = Real.sqrt j * Real.sqrt j := (Real.mul_self_sqrt h0).symm
    _ ≤ _ := mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1)

omit [DecidableEq ι] in
theorem remove_root {j : ℝ} (hμ : 0 < μ) (h : μ ≤ j) :
    1 ≤ μ ^ (-1/2 : ℝ) * Real.sqrt j := by
  rw [show (-1/2 : ℝ) = -(1/2 : ℝ) by norm_num,
    Real.rpow_neg hμ.le, ← Real.sqrt_eq_rpow, ← div_eq_inv_mul]
  exact (one_le_div (Real.sqrt_pos.mpr hμ)).mpr (Real.sqrt_le_sqrt h)

/-- The direction on J A and the original row direction are both spatial.
J times the derivative of A contributes K. The derivative of J contributes
C times the bound B on A. The remaining state has unchanged weight. -/
theorem spatial_matrix (slice : Slice m X e i J A μ B K)
    (hi : i ∈ α) (hit : i ≠ t) (hτ : τ ≠ t)
    (hμ : 0 < μ) (hb : 0 ≤ B) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hd : ∀ᵐ z ∂m, |directional e i J (X z)| ≤ C * Real.sqrt (J (X z)))
    (hu : ContDiff ℝ ∞ u)
    (hF : Controlled m (J ∘ X) (weight μ s t (shift i τ α)) F
      (state e α i τ u ∘ X)) :
    Controlled m (fun _ => 1) (weight μ s t α) ((C * B + K) * F)
      (term e α i τ (fun y => J y • A y) u ∘ X) := by
  have hj : ∀ᵐ z ∂m, 0 ≤ (J ∘ X) z := slice.range.mono fun _ hz => hμ.le.trans hz.1
  have hs := (smooth_term e α i τ (slice.spacing.smul slice.matrix) hu).continuous
  have hw : weight μ s t α ≤ 1 * weight μ s t (shift i τ α) := by
    rw [one_mul, ← space_space hi hit hτ]
  rw [← mul_one (C * B + K)]
  refine transfer hj (weight_pos hμ s t α).le zero_le_one (by positivity) hw
    (hs.comp_aestronglyMeasurable slice.chart) ?_ hF
  filter_upwards [slice.range, slice.bound, hd] with z hz ha hd'
  have h0 := hμ.le.trans hz.1
  have h := product_bound e i ((contDiff_infty_iff_fderiv.mp slice.spacing).1 (X z))
    ((contDiff_infty_iff_fderiv.mp slice.matrix).1 (X z)) h0 hd' ha.1 ha.2
  apply ((diff e i (fun y => J y • A y) (X z)).le_opNorm (state e α i τ u (X z))).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply h.trans
  dsimp only [Function.comp_apply]
  linarith only [mul_le_mul_of_nonneg_right (spacing_le_root h0 hz.2) hk]

/-- A time derivative hits J A. At the last order the gain μ^(3/10)
pays for part of the cost μ^(-1/2) of removing the state weight √J. -/
theorem time_matrix (slice : Slice m X e t J A μ B K)
    (ht : t ∈ α) (hτ : τ ≠ t) (hμ : 0 < μ)
    (hN : 2 ≤ 9/10 * (α.length : ℝ) - 6/5 * s)
    (hb : 0 ≤ B) (hc : 0 ≤ C) (hk : 0 ≤ K)
    (hd : ∀ᵐ z ∂m, |directional e t J (X z)| ≤ C)
    (hu : ContDiff ℝ ∞ u)
    (hF : Controlled m (J ∘ X) (weight μ s t (shift t τ α)) F
      (state e α t τ u ∘ X)) :
    Controlled m (fun _ => 1) (weight μ s t α) ((C * B + K) * μ ^ (-1/5 : ℝ) * F)
      (term e α t τ (fun y => J y • A y) u ∘ X) := by
  have hj : ∀ᵐ z ∂m, 0 ≤ (J ∘ X) z := slice.range.mono fun _ hz => hμ.le.trans hz.1
  have hs := (smooth_term e α t τ (slice.spacing.smul slice.matrix) hu).continuous
  have hw := weight_shift ht hτ hμ hN
  have he : (C * B + K) * μ ^ (-1/5 : ℝ) =
      ((C * B + K) * μ ^ (-1/2 : ℝ)) * μ ^ (3/10 : ℝ) := by
    rw [mul_assoc, ← Real.rpow_add hμ, show (-1/2 : ℝ) + 3/10 = -1/5 by norm_num]
  rw [he]
  refine transfer hj (weight_pos hμ s t α).le (by positivity) (by positivity) hw.le
    (hs.comp_aestronglyMeasurable slice.chart) ?_ hF
  filter_upwards [slice.range, slice.bound, hd] with z hz ha hd'
  have h := product_bound e t ((contDiff_infty_iff_fderiv.mp slice.spacing).1 (X z))
    ((contDiff_infty_iff_fderiv.mp slice.matrix).1 (X z)) (hμ.le.trans hz.1) hd' ha.1 ha.2
  apply ((diff e t (fun y => J y • A y) (X z)).le_opNorm (state e α t τ u (X z))).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply h.trans
  rw [mul_assoc (C * B + K)]
  exact (add_le_add le_rfl (mul_le_of_le_one_left hk hz.2)).trans
    (le_mul_of_one_le_right (by positivity) (remove_root hμ hz.1))

end Directional

section TimeRow
variable {Ω E U : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {e : ι → E} {X : Ω → E} {m : Measure Ω} {J : E → ℝ} {u : E → U} {C F : ℝ}

/-- One spatial hit on the coefficient of Vₜ. In particular J has not
been expanded as a reference plus a perturbation. -/
def jTerm (e : ι → E) (α : List ι) (i t : ι) (J : E → ℝ) (u : E → U) (x : E) :=
  directional e i J x • state e α i t u x

/-- The scalar specialization agrees with the term in the iterated
Leibniz expansion, including its exact multiplicity. -/
theorem jTerm_count (e : ι → E) (α : List ι) (i t : ι) (J V : E → ℝ) :
    oneDirection (directional e) α J (directional e t V) i =
      α.count i • jTerm e α i t J V := by
  rfl

/-- A time hit on J in J Vₜ keeps the original state index. We retain this
term with the sign it has after moving it to the right of the equation. -/
theorem time_hit (e : ι → E) (α : List ι) (t : ι) (J : E → ℝ)
    {V : E → ℝ} (hv : ContDiff ℝ ∞ V) (x : E) :
    -oneDirection (directional e) α J (directional e t V) t x =
      -(α.count t : ℝ) * directional e t J x * mixed (directional e) α V x := by
  by_cases ht : t ∈ α
  · rw [oneDirection, restore (smooth_rules e) ht hv, Pi.smul_apply, Pi.mul_apply,
      nsmul_eq_mul, neg_mul, neg_mul, mul_assoc]
  · simp [oneDirection, List.count_eq_zero_of_not_mem ht]

/-- For a spatial hit on J, the state gains one time derivative. The weight
comparison loses at most three tenths, and there is no further loss from
removing √J. The shifted estimate is the sole input on the state. -/
theorem spatial_J (hi : i ∈ α) (hit : i ≠ t) (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hc : 0 ≤ C) (hX : AEStronglyMeasurable X m)
    (hJ : ContDiff ℝ ∞ J) (hu : ContDiff ℝ ∞ u)
    (hj : ∀ᵐ z ∂m, 0 ≤ J (X z))
    (hd : ∀ᵐ z ∂m, |directional e i J (X z)| ≤ C * Real.sqrt (J (X z)))
    (hF : Controlled m (J ∘ X) (weight μ s t (shift i t α)) F
      (state e α i t u ∘ X)) :
    Controlled m (fun _ => 1) (weight μ s t α) (C * μ ^ (-3/10 : ℝ) * F)
      (jTerm e α i t J u ∘ X) := by
  have hs : ContDiff ℝ ∞ (jTerm e α i t J u) :=
    (smooth_diff e i hJ).smul (smooth_mixed e (shift i t α) hu)
  refine transfer hj (weight_pos hμ s t α).le (by positivity) hc
    (space_time hi hit hμ h1 s) (hs.continuous.comp_aestronglyMeasurable hX) ?_ hF
  filter_upwards [hd] with z hz
  change ‖directional e i J (X z) • state e α i t u (X z)‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)

end TimeRow

end
end Cusp.Singleton
