import MHDFourCusp.TiltedRoofSlope
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Fix the trace graph before invoking the energy-based restart.
Once the restart radius is known, shorten the lifted roof without
changing the cut, its data, or the nonzero roof support. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff BigOperators
namespace MHDFourCusp.TiltedCutoff

def shrinkRoof (θ : ℝ) (R T : Space → ℝ) (x : Space) :=
  (1-θ)*R x+θ*T x

theorem shrinkRoof_margin (θ : ℝ) (R T : Space → ℝ) (x : Space) :
    shrinkRoof θ R T x-R x = θ*(T x-R x) := by
  unfold shrinkRoof
  ring

theorem shrinkRoof_grad (θ : ℝ) {R T : Space → ℝ} {x : Space}
    (hR : DifferentiableAt ℝ R x) (hT : DifferentiableAt ℝ T x) (j : Fin 3) :
    g (shrinkRoof θ R T) x j = (1-θ)*g R x j + θ*g T x j := by
  have h := (hR.hasFDerivAt.const_mul (1-θ)).add (hT.hasFDerivAt.const_mul θ)
  unfold shrinkRoof g
  rw [h.fderiv]
  rfl

theorem shrinkRoof_cap (θ cap : ℝ) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    {R T : Space → ℝ} {x : Space}
    (hR : DifferentiableAt ℝ R x) (hT : DifferentiableAt ℝ T x)
    (hr : slopeSize R x ≤ cap) (ht : slopeSize T x ≤ cap) :
    slopeSize (shrinkRoof θ R T) x ≤ cap := by
  change (∑ j, |g (shrinkRoof θ R T) x j|) ≤ cap
  simp_rw [shrinkRoof_grad θ hR hT]
  calc
    _ ≤ ∑ j, ((1-θ)*|g R x j| + θ*|g T x j|) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      simpa only [abs_mul,abs_of_nonneg hθ,abs_of_nonneg (sub_nonneg.mpr hθ₁)] using
        abs_add_le ((1-θ)*g R x j) (θ*g T x j)
    _ = (1-θ)*slopeSize R x + θ*slopeSize T x := by
      simp only [slopeSize,Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ (1-θ)*cap + θ*cap := add_le_add
      (mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr hθ₁)) (mul_le_mul_of_nonneg_left ht hθ)
    _ = cap := by ring

/-- Positive roof lifetimes are shortened by the same factor on
all cuts. Their actual seams and their transverse periods are
unchanged. -/
theorem shorten_after_restart (d r cap : ℝ) (hd : 0 < d) (hr : 0 < r) :
    ∃ θ > 0, θ ≤ 1 ∧ θ*d < r ∧
      ∀ R T : Space → ℝ, ContDiff ℝ ∞ R → ContDiff ℝ ∞ T →
      (∀ x, slopeSize R x ≤ cap ∧ slopeSize T x ≤ cap) →
      (∀ x, 0 ≤ T x-R x ∧ T x-R x ≤ d) →
      ContDiff ℝ ∞ (shrinkRoof θ R T) ∧
      (∀ x, slopeSize (shrinkRoof θ R T) x ≤ cap) ∧
      (∀ x, 0 ≤ shrinkRoof θ R T x-R x ∧ shrinkRoof θ R T x-R x < r) ∧
      (∀ x, R x < shrinkRoof θ R T x ↔ R x < T x) ∧
      (∀ v, Function.Periodic R v → Function.Periodic T v →
        Function.Periodic (shrinkRoof θ R T) v) := by
  let θ := min 1 (r/(2*d))
  have hθ : 0 < θ := lt_min zero_lt_one (div_pos hr (mul_pos (by norm_num) hd))
  have hθ₁ : θ ≤ 1 := min_le_left _ _
  have hθr : θ*d < r := by
    have h := (le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hd)).mp (min_le_right 1 (r/(2*d)))
    linarith only [h,hr]
  refine ⟨θ,hθ,hθ₁,hθr,?_⟩
  intro R T hR hT hcap hB
  refine ⟨(contDiff_const.mul hR).add (contDiff_const.mul hT),?_,?_,?_,?_⟩
  · intro x
    exact shrinkRoof_cap θ cap hθ.le hθ₁ (hR.differentiable (by simp) x)
      (hT.differentiable (by simp) x) (hcap x).1 (hcap x).2
  · intro x
    rw [shrinkRoof_margin]
    exact ⟨mul_nonneg hθ.le (hB x).1,
      (mul_le_mul_of_nonneg_left (hB x).2 hθ.le).trans_lt hθr⟩
  · intro x
    rw [← sub_pos,shrinkRoof_margin,mul_pos_iff_of_pos_left hθ,sub_pos]
  · intro v hRp hTp x
    simp [shrinkRoof,hRp x,hTp x]

end MHDFourCusp.TiltedCutoff
#print axioms MHDFourCusp.TiltedCutoff.shorten_after_restart
