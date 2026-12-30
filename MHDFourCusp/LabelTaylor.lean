import MHDFourCusp.LabelPropagation

/-!
# A two-label-derivative Taylor estimate on a compact interval

The variables in this file are the perturbation parameter ε and the label
a. We apply the scalar Taylor estimate in ε to the first two derivatives
in a. The coefficients at ε = 0 need only be known on the closed interval:
the derivative there is unique even at either endpoint.
-/

set_option autoImplicit false
namespace MHDFourCusp.LabelPropagation
open Set Filter Topology MHD.PlaneEquations Mixed
open Commuted (D L)
open scoped ContDiff
noncomputable section

variable {f : Scalar} {q : Point} {k : ℕ} {A a r c : ℝ} {b d : ℝ → ℝ}

theorem direction_regular {m n : WithTop ℕ∞} (hf : ContDiffAt ℝ n f q) (v : Point) (hm : m+1 ≤ n) :
    ContDiffAt ℝ m (D v f) q :=
  (hf.fderiv_right hm).clm_apply contDiffAt_const

private theorem row_derivative (hf : DifferentiableAt ℝ f (r,a)) :
    HasDerivAt (fun y => f (r,y)) (L f (r,a)) a :=
  hf.hasFDerivAt.comp_hasDerivAt (f := fun y => (r,y)) a
    ((hasDerivAt_const _ r).prodMk (hasDerivAt_id' a))

theorem row_label (hf : ContDiffAt ℝ 2 f (r,a)) (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    dk k (fun y => f (r,y)) a = label k f (r,a) := by
  have h : deriv (fun y => f (r,y)) =ᶠ[𝓝 a] fun y => L f (r,y) := by
    have hc : ContinuousAt (fun y => (r,y)) a := continuousAt_const.prodMk continuousAt_id
    filter_upwards [hc.eventually (hf.eventually (by decide))] with y hy
    exact (row_derivative (hy.differentiableAt (by decide))).deriv
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact h.eq_of_nhds
  · have hl : ContDiffAt ℝ 1 (L f) (r,a) := direction_regular hf _ (by decide)
    exact h.deriv_eq.trans (row_derivative (hl.differentiableAt le_rfl)).deriv

theorem row_scale (hf : ContDiffAt ℝ 2 f (r,a)) (hk : 1 ≤ k) (h₂ : k ≤ 2)
    (he : ∀ y, f (r,y) = c * b y) :
    label k f (r,a) = c * dk k b a := by
  rw [← row_label hf hk h₂,funext he]
  have h (g : ℝ → ℝ) : deriv (fun y => c * g y) = fun y => c * deriv g y :=
    funext fun _ => deriv_const_mul_field c
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact congrFun (h b) a
  · change deriv (deriv (fun y => c*b y)) a = _
    rw [h,h]
    rfl

private theorem first_on {S : Set ℝ} (hs : UniqueDiffOn ℝ S)
    (hf : ∀ y ∈ S, DifferentiableAt ℝ f (r,y))
    (hb : Differentiable ℝ b) (he : ∀ y ∈ S, f (r,y) = b y)
    (ha : a ∈ S) : L f (r,a) = deriv b a := by
  have h₁ : HasDerivWithinAt b (L f (r,a)) S a :=
    (row_derivative (hf a ha)).hasDerivWithinAt.congr
      (fun y hy => (he y hy).symm) (he a ha).symm
  exact (h₁.derivWithin (hs _ ha)).symm.trans
    ((hb a).hasDerivAt.hasDerivWithinAt.derivWithin (hs _ ha))

theorem label_on {S : Set ℝ} (hs : UniqueDiffOn ℝ S)
    (hf : ∀ y ∈ S, ContDiffAt ℝ 2 f (r,y))
    (hb : ContDiff ℝ ∞ b) (he : ∀ y ∈ S, f (r,y) = b y)
    (hk : 1 ≤ k) (h₂ : k ≤ 2) (ha : a ∈ S) :
    label k f (r,a) = dk k b a := by
  have h {x} (hx : x ∈ S) := first_on hs (fun y hy => (hf y hy).differentiableAt (by decide))
    (hb.differentiable (by simp)) he hx
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact h ha
  · have hl (y) (hy : y ∈ S) : ContDiffAt ℝ 1 (L f) (r,y) :=
      direction_regular (hf y hy) _ (by decide)
    exact first_on hs (fun y hy => (hl y hy).differentiableAt le_rfl)
      ((contDiff_infty_iff_deriv.mp hb).2.differentiable (by simp))
      (fun _ hy => h hy) ha

private theorem swap (hf : ContDiffAt ℝ 2 f q) : time (L f) q = L (time f) q := by
  have h := (hf.fderiv_right (m := 1) (by decide)).differentiableAt le_rfl
  have he (v w : Point) : D v (D w f) q = fderiv ℝ (fderiv ℝ f) q v w := by
    simpa [D] using DFunLike.congr_fun
      (h.hasFDerivAt.clm_apply (hasFDerivAt_const w q)).fderiv v
  rw [time,L,L,time,he,he,hf.isSymmSndFDerivAt (by simp) (1,0) (0,1)]

private theorem commuting (hf : ContDiffAt ℝ 4 f q) (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    time (label k f) q = label k (time f) q := by
  rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
  · exact swap (hf.of_le (by decide))
  · have hl : ContDiffAt ℝ 2 (L f) q := direction_regular hf _ (by decide)
    have he : time (L f) =ᶠ[𝓝 q] L (time f) :=
      (hf.eventually (by decide)).mono fun _ hw => swap (hw.of_le (by decide))
    exact (swap hl).trans (DFunLike.congr_fun (he.fderiv_eq (𝕜 := ℝ)) _)

/-- Take the derivative in the label on each fixed-ε section. Its
value is defined at all ε, including those where the parameterized
family is only known to solve the equations for each ε separately. -/
def row (k : ℕ) (f : Scalar) (q : Point) := dk k (fun y => f (q.1,y)) q.2

private theorem row_regular (hf : ContDiffAt ℝ 4 f (0,a)) (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    ContDiffAt ℝ 2 (row k f) (0,a) ∧
    HasDerivAt (fun ε => row k f (ε,a)) (label k (time f) (0,a)) 0 := by
  have he : row k f =ᶠ[𝓝 (0,a)] label k f := by
    filter_upwards [hf.eventually (by decide)] with p hp
    exact row_label (hp.of_le (by decide)) hk h₂
  have hl : ContDiffAt ℝ 2 (label k f) (0,a) := by
    have hl : ContDiffAt ℝ 3 (L f) (0,a) := direction_regular hf _ (by decide)
    rcases (show k = 1 ∨ k = 2 by omega) with rfl|rfl
    · exact hl.of_le (by decide)
    · exact direction_regular hl (0,1) (by decide)
  refine ⟨hl.congr_of_eventuallyEq he,?_⟩
  have h₀ : ContinuousAt (fun ε => (ε,a)) (0:ℝ) := continuousAt_id.prodMk continuousAt_const
  have hh : (fun ε => row k f (ε,a)) =ᶠ[𝓝 (0:ℝ)] (fun ε => label k f (ε,a)) :=
    h₀.eventually he
  rw [hh.hasDerivAt_iff,← commuting hf hk h₂]
  exact (hl.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
    (f := fun ε => (ε,a)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ a))

/-- Equality of the two coefficients along the closed interval suffices;
no extension of these identities to a larger interval is necessary. -/
theorem taylor {S : Set ℝ} (hc : IsCompact S) (hs : UniqueDiffOn ℝ S)
    (hf : ∀ a ∈ S, ContDiffAt ℝ 4 f (0,a))
    (hb : ContDiff ℝ ∞ b) (hd : ContDiff ℝ ∞ d)
    (h₀ : ∀ a ∈ S, f (0,a) = b a)
    (h₁ : ∀ a ∈ S, HasDerivAt (fun ε => f (ε,a)) (d a) 0)
    (hk : 1 ≤ k) (h₂ : k ≤ 2) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ a ∈ S,
      |row k f (ε,a) - (dk k b a + ε * dk k d a)| ≤ C * ε^2 := by
  have h₃ (a) (ha : a ∈ S) : time f (0,a) = d a := by
    have h : HasDerivAt (fun ε => f (ε,a)) (time f (0,a)) 0 :=
      ((hf a ha).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
        (f := fun ε => (ε,a)) 0 ((hasDerivAt_id' (0:ℝ)).prodMk (hasDerivAt_const _ a))
    exact h.unique (h₁ a ha)
  have ht (a) (ha : a ∈ S) : ContDiffAt ℝ 2 (time f) (0,a) :=
    direction_regular (hf a ha) (1,0) (by decide)
  have h₄ (a) (ha : a ∈ S) : HasDerivAt (fun ε => row k f (ε,a)) (dk k d a) 0 := by
    rw [←label_on hs ht hd h₃ hk h₂ ha]
    exact (row_regular (hf a ha) hk h₂).2
  obtain ⟨C,hC,hu⟩ := MHD.Linearized.Scaled.Slab.quadratic hc (f := row k f) (d := dk k d)
    (fun a ha => (row_regular (hf a ha) hk h₂).1) h₄
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with ε h a ha
  have h₅ : row k f (0,a) = dk k b a :=
    (row_label ((hf a ha).of_le (by decide)) hk h₂).trans
      (label_on hs (fun y hy => (hf y hy).of_le (by decide)) hb h₀ hk h₂ ha)
  have h₆ := h a ha
  rwa [Real.norm_eq_abs,h₅,smul_eq_mul] at h₆

end
end MHDFourCusp.LabelPropagation
