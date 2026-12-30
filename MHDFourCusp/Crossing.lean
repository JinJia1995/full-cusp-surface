import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Crossing a characteristic strip

Section 3, equation `ip:cross`. The map `(t,a) ↦ (t,X(t,a))` parametrizes
one family. Its inverse label is `α`. Another characteristic `Y` crosses
the strip `|α| ≤ A`. The speed gap fixes the direction in which its label
moves. Even when the spacing is very small, the total variation of the
label controls the time integral of the reciprocal spacing.
-/

namespace MHDFourCusp.Crossing

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

/-- Spacing evaluated at the current inverse label. -/
def spacing (X α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ X (p.1, α p) (0, 1)

/-- The characteristic chart and its local inverse at a physical event `p`.
The differentiability of the inverse label is a consequence. -/
structure ChartAt (X α : ℝ × ℝ → ℝ) (p : ℝ × ℝ) (c : ℝ) : Prop where
  regular : ContDiffAt ℝ 1 X (p.1, α p)
  point : X (p.1, α p) = p.2
  inverse : ∀ᶠ z in 𝓝 (p.1, α p), α (z.1, X z) = z.2
  speed : fderiv ℝ X (p.1, α p) (1, 0) = c
  positive : 0 < spacing X α p

/-- The second row of the inverse differential. -/
def inverseRow (c J : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  J⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - c • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem inverseRow_apply (c J r s : ℝ) : inverseRow c J (r,s) = (s - c * r) / J := by
  change J⁻¹ * (s - c * r) = _
  rw [div_eq_mul_inv, mul_comm]

private theorem expand (L : ℝ × ℝ →L[ℝ] ℝ) (r s : ℝ) :
    L (r, s) = L (1, 0) * r + L (0, 1) * s := by
  have hv : (r, s) = r • ((1, 0) : ℝ × ℝ) + s • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

variable {X α : ℝ × ℝ → ℝ} {p : ℝ × ℝ} {c : ℝ}

/-- Invert the triangular differential of the full chart. The local inverse
identity is needed only on a neighbourhood in parameter space. -/
theorem ChartAt.inverse_derivative (h : ChartAt X α p c) :
    HasFDerivAt α (inverseRow c (spacing X α p)) p := by
  let L := fderiv ℝ X (p.1, α p)
  let T := ContinuousLinearMap.fst ℝ ℝ ℝ
  let R := inverseRow c (spacing X α p)
  have hL (r s : ℝ) : L (r, s) = c * r + spacing X α p * s := by
    rw [expand, show L (1,0) = c from h.speed]
    rfl
  have hJ := h.positive.ne'
  have left : Function.LeftInverse (T.prod R) (T.prod L) := by
    rintro ⟨r, s⟩
    change (r, inverseRow c (spacing X α p) (r, L (r, s))) = (r, s)
    rw [inverseRow_apply, hL, add_sub_cancel_left, mul_div_cancel_left₀ _ hJ]
  have right : Function.RightInverse (T.prod R) (T.prod L) := by
    rintro ⟨r, s⟩
    change (r, L (r, inverseRow c (spacing X α p) (r, s))) = (r, s)
    rw [inverseRow_apply, hL, mul_div_cancel₀ _ hJ, add_sub_cancel]
  let e := ContinuousLinearEquiv.equivOfInverse (T.prod L) (T.prod R) left right
  let F (z : ℝ × ℝ) := (z.1, X z)
  let G (z : ℝ × ℝ) := (z.1, α z)
  have hf : HasFDerivAt F (e : ℝ × ℝ →L[ℝ] ℝ × ℝ) (p.1, α p) :=
    hasFDerivAt_fst.prodMk (h.regular.differentiableAt le_rfl).hasFDerivAt
  have hs := (contDiffAt_fst.prodMk h.regular).hasStrictFDerivAt' hf le_rfl
  have hl : ∀ᶠ z in 𝓝 (p.1, α p), G (F z) = z := by
    filter_upwards [h.inverse] with z hz
    exact Prod.ext rfl hz
  have hg := (hs.to_local_left_inverse hl).hasFDerivAt.snd
  have hp : F (p.1, α p) = p := Prod.ext rfl h.point
  change HasFDerivAt α R (F (p.1, α p)) at hg
  rw [hp] at hg
  exact hg

theorem ChartAt.direction (h : ChartAt X α p c) (r s : ℝ) :
    fderiv ℝ α p (r, s) = (s - c * r) / spacing X α p := by
  rw [h.inverse_derivative.fderiv, inverseRow_apply]

theorem ChartAt.spatial (h : ChartAt X α p c) :
    fderiv ℝ α p (0, 1) = 1 / spacing X α p := by simp [h.direction]

theorem ChartAt.transport (h : ChartAt X α p c) :
    fderiv ℝ α p (1, c) = 0 := by simp [h.direction]

theorem ChartAt.continuous_spacing (h : ChartAt X α p c) :
    ContinuousAt (spacing X α) p := by
  have hF := (h.regular.fderiv_right (m := 0) (by simp)).continuousAt
  have hG := continuousAt_fst.prodMk h.inverse_derivative.continuousAt
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).continuous.continuousAt).comp
    (hF.comp (f := fun z : ℝ × ℝ => (z.1, α z)) hG)

/-- The label seen by another characteristic. -/
def label (α : ℝ × ℝ → ℝ) (Y : ℝ → ℝ) (t : ℝ) : ℝ := α (t, Y t)

variable {Y : ℝ → ℝ} {t d : ℝ}

/-- The first identity of `ip:cross`. Here `c` and `d` are the speeds of
the two families evaluated at the same physical point. -/
theorem label_derivative (h : ChartAt X α (t, Y t) c) (hy : HasDerivAt Y d t) :
    HasDerivAt (label α Y) ((d - c) / spacing X α (t, Y t)) t := by
  have hα := h.inverse_derivative.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk hy)
  rw [inverseRow_apply, mul_one] at hα
  exact hα

/-- Speeds `ci` and `cj` are evaluated along `Y`. A single choice of sign
`σ` orients the speed gap on the whole time interval. -/
structure Segment (X α : ℝ × ℝ → ℝ) (Y ci cj : ℝ → ℝ) (I : Set ℝ) (σ δ : ℝ) : Prop where
  chart : ∀ t ∈ I, ChartAt X α (t, Y t) (ci t)
  ray : ∀ t ∈ I, HasDerivAt Y (cj t) t
  sign : |σ| = 1
  gap_pos : 0 < δ
  gap : ∀ t ∈ I, δ ≤ σ * (cj t - ci t)

variable {ci cj : ℝ → ℝ} {I : Set ℝ} {σ δ A u v : ℝ}

theorem Segment.oriented_derivative (h : Segment X α Y ci cj I σ δ) (ht : t ∈ I) :
    HasDerivAt (fun s => σ * label α Y s)
      (σ * (cj t - ci t) / spacing X α (t, Y t)) t := by
  rw [mul_div_assoc]
  exact (label_derivative (h.chart t ht) (h.ray t ht)).const_mul σ

theorem Segment.strictMono (h : Segment X α Y ci cj I σ δ) (hI : Convex ℝ I) :
    StrictMonoOn (fun t => σ * label α Y t) I := by
  apply strictMonoOn_of_deriv_pos hI
    (fun _ ht => (h.oriented_derivative ht).continuousAt.continuousWithinAt)
  intro s hs
  have hs' := interior_subset hs
  rw [(h.oriented_derivative hs').deriv]
  exact div_pos (h.gap_pos.trans_le (h.gap s hs')) (h.chart s hs').positive

/-- The ray cannot leave a strip and then reenter it. -/
theorem Segment.single_crossing (h : Segment X α Y ci cj I σ δ) (hI : Convex ℝ I) (A : ℝ) :
    {t ∈ I | |label α Y t| ≤ A}.OrdConnected := by
  have hm := (h.strictMono hI).monotoneOn
  have he (s : ℝ) : |σ * label α Y s| = |label α Y s| := by
    rw [abs_mul, h.sign, one_mul]
  rw [ordConnected_def]
  rintro u ⟨hu, hau⟩ v ⟨hv, hav⟩ t ht
  have htI := hI.ordConnected.out hu hv ht
  refine ⟨htI, ?_⟩
  rw [← he, abs_le] at hau hav ⊢
  exact ⟨hau.1.trans (hm hu htI ht.1), (hm htI hv ht.2).trans hav.2⟩

theorem Segment.continuous_inverse_spacing (h : Segment X α Y ci cj I σ δ) :
    ContinuousOn (fun t => 1 / spacing X α (t, Y t)) I := by
  intro t ht
  have hc := (h.chart t ht).continuous_spacing.comp
    (f := fun s => (s, Y s)) ((continuousAt_id' t).prodMk (h.ray t ht).continuousAt)
  exact (continuousAt_const.div hc (h.chart t ht).positive.ne').continuousWithinAt

/-- Only continuity is required at the endpoints in this form of the integral
estimate. The differential inequality is used strictly between them. -/
theorem integral_le_variation {b J : ℝ → ℝ} (huv : u ≤ v)
    (hb : ContinuousOn b (Icc u v))
    (hJ : ContinuousOn (fun t => 1 / J t) (Icc u v))
    (hd : ∀ t ∈ Ioo u v, HasDerivAt b (σ * (cj t - ci t) / J t) t)
    (hp : ∀ t ∈ Ioo u v, 0 < J t)
    (hg : ∀ t ∈ Ioo u v, δ ≤ σ * (cj t - ci t)) :
    δ * (∫ t in u..v, 1 / J t) ≤ b v - b u := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le huv hb
    (fun t ht => (hd t ht).hasDerivWithinAt) (continuousOn_const.mul hJ).integrableOn_Icc
  intro t ht
  rw [← mul_div_assoc, mul_one]
  exact (div_le_div_iff_of_pos_right (hp t ht)).mpr (hg t ht)

/-- The second inequality of `ip:cross`. The endpoints may be anywhere in
the strip, including strictly between its two walls. -/
theorem Segment.integral_le (h : Segment X α Y ci cj I σ δ) (huv : u ≤ v)
    (hsub : Icc u v ⊆ I) (hu : |label α Y u| ≤ A) (hv : |label α Y v| ≤ A) :
    (∫ t in u..v, 1 / spacing X α (t, Y t)) ≤ 2 * A / δ := by
  have hin : Ioo u v ⊆ I := Ioo_subset_Icc_self.trans hsub
  rw [le_div_iff₀' h.gap_pos]
  calc
    _ ≤ σ * label α Y v - σ * label α Y u :=
      integral_le_variation (b := fun t => σ * label α Y t)
        (J := fun t => spacing X α (t, Y t)) (ci := ci) (cj := cj) (σ := σ) huv
        (fun _ ht => (h.oriented_derivative (hsub ht)).continuousAt.continuousWithinAt)
        (h.continuous_inverse_spacing.mono hsub)
        (fun _ ht => h.oriented_derivative (hin ht))
        (fun t ht => (h.chart t (hin ht)).positive) (fun t ht => h.gap t (hin ht))
    _ ≤ |σ * label α Y v - σ * label α Y u| := le_abs_self _
    _ ≤ |σ * label α Y v| + |σ * label α Y u| := abs_sub _ _
    _ ≤ 2 * A := by
      rw [abs_mul, abs_mul, h.sign, one_mul, one_mul, two_mul]
      exact add_le_add hv hu

/-- The physical wave component along a crossing has a small integral
when its product with the spacing is uniformly small. -/
theorem Segment.wave_integral_le (h : Segment X α Y ci cj I σ δ) (huv : u ≤ v)
    (hsub : Icc u v ⊆ I) (hu : |label α Y u| ≤ A) (hv : |label α Y v| ≤ A)
    {W : ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) (hc : ContinuousOn W (Icc u v))
    (hb : ∀ t ∈ Icc u v, |spacing X α (t, Y t) * W t| ≤ K) :
    (∫ t in u..v, |W t|) ≤ K * (2 * A / δ) := by
  have hi := (h.continuous_inverse_spacing.mono hsub).intervalIntegrable_of_Icc
    (μ := volume) huv
  calc
    _ ≤ ∫ t in u..v, K * (1 / spacing X α (t, Y t)) := by
      apply intervalIntegral.integral_mono_on huv
        (hc.abs.intervalIntegrable_of_Icc huv) (hi.const_mul K)
      intro t ht
      have hp := (h.chart t (hsub ht)).positive
      have hm := hb t ht
      rwa [abs_mul, abs_of_pos hp, ← le_div_iff₀' hp, ← mul_one K,
        mul_div_assoc] at hm
    _ = K * (∫ t in u..v, 1 / spacing X α (t, Y t)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ K * (2 * A / δ) := mul_le_mul_of_nonneg_left (h.integral_le huv hsub hu hv) hK

/-- The numerator in the equation for a field transported across the strip.
Time in this expression is differentiated at fixed label. -/
def source (Z : ℝ × ℝ → ℝ) (q : ℝ × ℝ) (J speedGap : ℝ) : ℝ :=
  J * fderiv ℝ Z q (1, 0) + speedGap * fderiv ℝ Z q (0, 1)

theorem source_along_ray {Z : ℝ × ℝ → ℝ} (h : ChartAt X α (t, Y t) c)
    (hy : HasDerivAt Y d t) (hz : DifferentiableAt ℝ Z (t, label α Y t)) :
    HasDerivAt (fun s => Z (s, label α Y s))
      (source Z (t, label α Y t) (spacing X α (t, Y t)) (d - c) /
        spacing X α (t, Y t)) t := by
  have hd := hz.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (label_derivative h hy))
  convert hd using 1
  rw [expand, source]
  have hJ := h.positive.ne'
  field_simp
  ring

private theorem variation {z F g : ℝ → ℝ} (huv : u ≤ v)
    (hc : ContinuousOn z (Icc u v)) (hg : ContinuousOn g (Icc u v))
    (hd : ∀ t ∈ Ioo u v, HasDerivAt z (F t) t) (hb : ∀ t ∈ Ioo u v, |F t| ≤ g t) :
    |z v - z u| ≤ ∫ s in u..v, g s := by
  rw [abs_sub_le_iff]
  constructor
  · exact intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le huv hc
      (fun t ht => (hd t ht).hasDerivWithinAt) hg.integrableOn_Icc
      (fun t ht => (abs_le.mp (hb t ht)).2)
  · have hn := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
      (g' := fun t => -F t) huv hc.neg
      (fun t ht => (hd t ht).neg.hasDerivWithinAt) hg.integrableOn_Icc
      (fun t ht => neg_le.mp (abs_le.mp (hb t ht)).1)
    simpa only [Pi.neg_apply, neg_sub_neg] using hn

/-- Equation `ip:cross-cost`. Apply this with `Z` a time derivative of a
different family and `K = C ε^(p+1)`. There is no positive lower bound on
the spacing among the constants in this estimate. -/
theorem Segment.crossing_cost (h : Segment X α Y ci cj I σ δ) (huv : u ≤ v)
    (hsub : Icc u v ⊆ I) (hu : |label α Y u| ≤ A) (hv : |label α Y v| ≤ A)
    {Z : ℝ × ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hz : ∀ t ∈ Icc u v, DifferentiableAt ℝ Z (t, label α Y t))
    (hb : ∀ t ∈ Ioo u v,
      |source Z (t, label α Y t) (spacing X α (t, Y t)) (cj t - ci t)| ≤ K) :
    |Z (v, label α Y v) - Z (u, label α Y u)| ≤ K * (2 * A / δ) := by
  have hd (s : ℝ) (hs : s ∈ Icc u v) :=
    source_along_ray (h.chart s (hsub hs)) (h.ray s (hsub hs)) (hz s hs)
  calc
    _ ≤ ∫ t in u..v, K * (1 / spacing X α (t, Y t)) := by
      refine variation (z := fun t => Z (t, label α Y t)) huv
        (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
        (continuousOn_const.mul (h.continuous_inverse_spacing.mono hsub))
        (fun t ht => hd t (Ioo_subset_Icc_self ht)) ?_
      intro t ht
      have hp := (h.chart t (hsub (Ioo_subset_Icc_self ht))).positive
      rw [abs_div, abs_of_pos hp, ← mul_div_assoc, mul_one]
      exact div_le_div_of_nonneg_right (hb t ht) hp.le
    _ = K * (∫ t in u..v, 1 / spacing X α (t, Y t)) :=
      intervalIntegral.integral_const_mul _ _
    _ ≤ K * (2 * A / δ) := mul_le_mul_of_nonneg_left (h.integral_le huv hsub hu hv) hK

/-- Separation of two strips. Unlike the gap for the crossing identity,
this comparison takes the speeds at the two different points on the rays.
For `δ * t > 2 * A` every ray from the second strip lies strictly to the right. -/
theorem strip_separation {Y₁ Y₂ : ℝ → ℝ} (ht : 0 ≤ t)
    (h₁ : |Y₁ 0| ≤ A) (h₂ : |Y₂ 0| ≤ A)
    (hc₁ : ContinuousOn Y₁ (Icc 0 t)) (hc₂ : ContinuousOn Y₂ (Icc 0 t))
    (hd₁ : ∀ s ∈ Ioo 0 t, HasDerivAt Y₁ (ci s) s)
    (hd₂ : ∀ s ∈ Ioo 0 t, HasDerivAt Y₂ (cj s) s)
    (hg : ∀ s ∈ Ioo 0 t, δ ≤ cj s - ci s) :
    -2 * A + δ * t ≤ Y₂ t - Y₁ t := by
  have h := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (φ := fun _ => δ) (g' := fun s => cj s - ci s) ht (hc₂.sub hc₁)
    (fun s hs => ((hd₂ s hs).sub (hd₁ s hs)).hasDerivWithinAt)
    continuousOn_const.integrableOn_Icc hg
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  linarith only [h, (abs_le.mp h₁).2, (abs_le.mp h₂).1]

end
end MHDFourCusp.Crossing
