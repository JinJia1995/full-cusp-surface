import Fine
import Mathlib.Algebra.QuadraticDiscriminant

/-!
# Pairing the commuted errors with state columns in Section 9

The input fields are the scalar components before applying the derivative
weight ρ. The fine error has no spacing in its square integral, while the
state is controlled with density J. Removing that density costs μ^(-1/2).
For the rough error we either use an unweighted test or keep J in the
pairing. In both cases only the original error loss of μ^(-4/5) remains.
-/
namespace Cusp.Pairing
noncomputable section
open MeasureTheory Slice Exchange

variable {Ω T : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {P : Family T Ω} {d n p : ℕ} {a b : ℝ} {u v : T → Ω → ℝ}

/-- The constant is uniform over the slices. Integrability concerns the
signed product, and the bound controls the integral of its absolute value. -/
def Estimate (m : Measure Ω) (P : Family T Ω) (d n p : ℕ)
    (r : ℝ) (f : T → Ω → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s, Integrable (f s) m ∧
    Slice.weight P d n p s ^ 2 * (∫ z, |f s z| ∂m) ≤ C * P.μ s ^ r * P.F s ^ 2

/-- Integrate J times the square of x |f| + |g| for every real x.
The discriminant argument also covers vanishing norms. -/
theorem cauchy {J f g : Ω → ℝ} (cJ : Continuous J) (hJ : ∀ z, 0 ≤ J z)
    (cf : Continuous f) (cg : Continuous g) :
    Integrable (fun z => J z * (f z * g z)) m ∧
    (∫ z, |J z * (f z * g z)| ∂m) ≤ size m J f * size m J g := by
  have ip := Spatial.integrable_slice m (cJ.mul (cf.mul cg))
  have i₁ := int_sq m cJ cf
  have i₂ := int_sq m cJ cg
  have hp (x : ℝ) : 0 ≤ size m J f ^ 2 * (x * x) +
      (2 * (∫ z, |J z * (f z * g z)| ∂m)) * x + size m J g ^ 2 := by
    have hs : 0 ≤ ∫ z, (x*x) * (J z * ‖f z‖ ^ 2) +
        (2*x) * |J z * (f z * g z)| + J z * ‖g z‖ ^ 2 ∂m := by
      apply integral_nonneg
      intro z
      simp only [Pi.zero_apply]
      rw [abs_mul, abs_of_nonneg (hJ z), abs_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      linarith only [mul_nonneg (hJ z) (sq_nonneg (x * |f z| + |g z|))]
    have hf := i₁.const_mul (x*x)
    have hg := ip.abs.const_mul (2*x)
    have ht : Integrable (fun z => (x*x) * (J z * ‖f z‖ ^ 2) +
        (2*x) * |J z * (f z * g z)|) m := hf.add hg
    rw [integral_add ht i₂, integral_add hf hg, integral_const_mul,
      integral_const_mul] at hs
    rw [size_sq (Filter.Eventually.of_forall hJ), size_sq (Filter.Eventually.of_forall hJ)]
    linarith only [hs]
  have hd := discrim_le_zero hp
  unfold discrim at hd
  refine ⟨ip, le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩
  linarith only [hd]

/-- Both factors use the same density. Each adjusted weight contributes
exactly its own exponent to the final estimate. -/
theorem weighted (hu : Control m P (Selection.adjusted P d n p a) u)
    (hv : Control m P (Selection.adjusted P d n p b) v)
    (cu : ∀ s, Continuous (u s)) (cv : ∀ s, Continuous (v s)) :
    Estimate m P d n p (a+b) (fun s z => P.J s z * (u s z * v s z)) := by
  obtain ⟨U,hU,fu⟩ := hu.estimate (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le) cu
  obtain ⟨V,hV,fv⟩ := hv.estimate (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le) cv
  refine ⟨U*V, mul_nonneg hU hV, ?_⟩
  intro s
  obtain ⟨ip, hp⟩ := cauchy (m := m) (P.cont s)
    (fun z => (P.pos s).le.trans (P.lo s z)) (cu s) (cv s)
  have h₁ := fu s
  have h₂ := fv s
  rw [Selection.adjusted, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) a)] at h₁
  rw [Selection.adjusted, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) b)] at h₂
  have hx := mul_le_mul h₁ h₂ (mul_nonneg (Slice.positive P d n p s).le (Real.sqrt_nonneg _))
    (mul_nonneg (mul_nonneg hU (P.nonneg s)) (Real.rpow_pos_of_pos (P.pos s) _).le)
  refine ⟨ip, (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans ?_⟩
  rw [Real.rpow_add (P.pos s)]
  linarith only [hx]

theorem unweighted (hu : Control m (Selection.flat P) (Selection.adjusted P d n p a) u)
    (hv : Control m (Selection.flat P) (Selection.adjusted P d n p b) v)
    (cu : ∀ s, Continuous (u s)) (cv : ∀ s, Continuous (v s)) :
    Estimate m P d n p (a+b) (fun s z => u s z * v s z) := by
  have h := weighted (P := Selection.flat P) (d := d) (n := n) (p := p)
    (a := a) (b := b) hu hv cu cv
  simpa only [Estimate, Selection.flat, Slice.weight, one_mul] using h

/-- The spacing lower bound supplies the half power needed by the state. -/
theorem remove (hu : Control m P (Slice.weight P d n p) u) :
    Control m (Selection.flat P) (Selection.adjusted P d n p (-1/2)) u := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  intro s
  obtain ⟨g,cg,hg,he⟩ := h s
  refine ⟨g,cg,hg,?_⟩
  have hr := (Product.remove_density (P.pos s) (Filter.Eventually.of_forall (P.lo s))
    cg.aemeasurable (int_sq m (P.cont s) cg)).2
  change Selection.adjusted P d n p (-1/2) s * size m 1 g ≤ C * P.F s
  rw [Selection.adjusted, div_mul_eq_mul_div, div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _),
    neg_div]
  refine (mul_le_mul_of_nonneg_left hr (Slice.positive P d n p s).le).trans ?_
  rw [mul_left_comm, mul_comm (C * P.F s)]
  exact mul_le_mul_of_nonneg_left he (Real.rpow_pos_of_pos (P.pos s) _).le

/-- Since J ≤ 1 any unweighted error may also be estimated with J. -/
theorem insert {w : T → ℝ} (hw : ∀ s, 0 ≤ w s)
    (hu : Control m (Selection.flat P) w u) : Control m P w u := by
  obtain ⟨C,hC,h⟩ := hu
  refine ⟨C,hC,?_⟩
  intro s
  obtain ⟨g,cg,hg,he⟩ := h s
  refine ⟨g,cg,hg,?_⟩
  have hs : size m (P.J s) g ≤ size m 1 g := by
    apply Real.sqrt_le_sqrt
    exact integral_mono (int_sq m (P.cont s) cg) (int_sq m (Selection.flat P |>.cont s) cg)
      (fun z => mul_le_mul_of_nonneg_right (P.hi s z) (sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left hs (hw s)).trans he

/-- Fine error times a state, without J in the pairing. -/
theorem fine (hu : Control m (Selection.flat P) (Selection.adjusted P d n p (-3/10)) u)
    (hv : Control m P (Slice.weight P d n p) v)
    (cu : ∀ s, Continuous (u s)) (cv : ∀ s, Continuous (v s)) :
    Estimate m P d n p (-4/5) (fun s z => u s z * v s z) := by
  rw [show (-4/5 : ℝ) = -3/10 + -1/2 by norm_num]
  exact unweighted hu (remove hv) cu cv

/-- Rough error times an unweighted geometry column. -/
theorem rough (hu : Control m (Selection.flat P) (Selection.adjusted P d n p (-4/5)) u)
    (hv : Control m (Selection.flat P) (Slice.weight P d n p) v)
    (cu : ∀ s, Continuous (u s)) (cv : ∀ s, Continuous (v s)) :
    Estimate m P d n p (-4/5) (fun s z => u s z * v s z) := by
  have hv' : Control m (Selection.flat P) (Selection.adjusted P d n p 0) v := by
    exact hv.relax (fun s => by simp [Selection.adjusted])
  simpa only [add_zero] using unweighted hu hv' cu cv

/-- Rough error times a state with J in the pairing. -/
theorem rough_weighted (hu : Control m (Selection.flat P) (Selection.adjusted P d n p (-4/5)) u)
    (hv : Control m P (Slice.weight P d n p) v)
    (cu : ∀ s, Continuous (u s)) (cv : ∀ s, Continuous (v s)) :
    Estimate m P d n p (-4/5) (fun s z => P.J s z * (u s z * v s z)) := by
  have hv' : Control m P (Selection.adjusted P d n p 0) v := by
    exact hv.relax (fun s => by simp [Selection.adjusted])
  have hu' := insert (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le) hu
  simpa only [add_zero] using weighted hu' hv' cu cv

section Rows

open Composition Chain Weights
open scoped ContDiff

variable {ι τ E F : Type*} [DecidableEq ι] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {N : ℕ} {e : ι → E} {t : ι} {X : T → Ω → E} {q r : T → E → F}
  {K : Set F} {C B : ℝ} {α : List ι} {A : τ → F → ℝ} {f : F → ℝ}

/-- Direct use of the fine row estimate. Continuity of the corrected
source follows from its three constituent expressions. -/
theorem corrected_pair [Fintype ι] (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (ba : ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (hn : α.length = N) (htop : 2*s₀ d ≤ (N : ℝ))
    (hs : First m P d e t X q r ν α A Z B) (hg : Geometry m P d e t X q r α πH)
    (hv : Control m P (Slice.weight P d N (α.count t)) v)
    (cv : ∀ s, Continuous (v s)) :
    Estimate m P d N (α.count t) (-4/5)
      (fun s z => corrected e t ν α A Z f πH (q s) (r s) (X s z) * v s z) := by
  refine fine (h.fine_control ν hA Z hf πH hB bg ba dz hn htop hs hg) hv ?_ cv
  intro s
  exact (((source_smooth e ν α hA Z hf (h.state s) (h.ref s)).continuous.add
    (timeTerm_continuous e t ν α hA Z (h.state s) (h.ref s))).sub
      (limited_continuous e ν α hA Z hf πH (h.state s) (h.ref s))).comp (h.cont s)

/-- A rough row pairs both with an unweighted geometry variable u and
with a state v in the density J. This includes order zero. -/
theorem source_pairs (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (hn : α.length ≤ N)
    (hu : Control m (Selection.flat P) (Slice.weight P d α.length (α.count t)) u)
    (hv : Control m P (Slice.weight P d α.length (α.count t)) v)
    (cu : ∀ s, Continuous (u s)) (cv : ∀ s, Continuous (v s)) :
    Estimate m P d α.length (α.count t) (-4/5)
      (fun s z => source e ν α A Z f (q s) (r s) (X s z) * u s z) ∧
    Estimate m P d α.length (α.count t) (-4/5)
      (fun s z => P.J s z * (source e ν α A Z f (q s) (r s) (X s z) * v s z)) := by
  have he := h.rough_control ν hA Z hf hB bg hn
  have ce (s : T) := (source_smooth e ν α hA Z hf (h.state s) (h.ref s)).continuous.comp (h.cont s)
  exact ⟨rough he hu ce cu, rough_weighted he hv ce cv⟩

end Rows

end
end Cusp.Pairing
