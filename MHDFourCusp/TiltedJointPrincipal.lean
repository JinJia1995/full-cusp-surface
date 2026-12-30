import MHDFourCusp.TiltedJointLocalWork

/-!
# First derivatives of the physical principal symbol

The normal derivative of J need only be bounded. In the normal principal
symbol this derivative occurs next to σ, which is small. We differentiate
each principal symbol only in the direction in which it occurs.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open PressureEnergy (Dir vec partialD partial_eq)
open PressureRows (HasD D)
open LowerMaterial (apply_le scalar_le)
open scoped ContDiff

variable {k : Cut} {x : Point} {m ε M L c P A B K C : ℝ}

def symbolCost (P : ℝ) := 1 + 3*P + P*P

private theorem directional {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : Point} (j : Dir) {f : Point → E} (h : DifferentiableAt ℝ f p) :
    HasD p (vec j) f (partialD j f p) :=
  ⟨h,(partial_eq h j).symm⟩

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem matrix_C1 (j : Dir) : ContDiffAt ℝ 1 (matrix k.q j) (k.F x) := by
  have a := h.transport.frame
  have hp : ContDiffAt ℝ 1 (fun z => ColumnFlux.principal (Top.c k.q z) j) (k.F x) := by
    cases j with
    | t => exact a.J.smul (contDiffAt_const (c := ContinuousLinearMap.id ℝ State))
    | a => exact ((a.J.mul a.drift).smul
        (contDiffAt_const (c := ContinuousLinearMap.id ℝ State))).add a.M
    | y i => exact a.J.smul (a.D i)
  let R : (State →L[ℝ] State) →L[ℝ] (State →L[ℝ] ℝ) →L[ℝ] State →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ State State ℝ).flip
  have hR : ContDiffAt ℝ 1 R (ColumnFlux.principal (Top.c k.q (k.F x)) j) :=
    (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := 1) (E := State →L[ℝ] State)
      (F := (State →L[ℝ] ℝ) →L[ℝ] State →L[ℝ] ℝ) R).contDiffAt
  exact (hR.comp (k.F x) hp).clm_comp a.A

theorem principal_derivative (j : Dir) (w : State) :
    let p := k.F x
    let U := fun z => ColumnFlux.principal (Top.c k.q z) j w
    ∃ v, HasD p (vec j) U v ∧ ‖U p‖ ≤ symbolCost P * ‖w‖ ∧
      ‖v‖ ≤ symbolCost P * ε * ‖w‖ := by
  intro p U
  let f := k.G.fields
  have d := h.transport
  have b := d.coeff
  have a := d.frame
  have hp := zero_le_one.trans b.one
  have he := d.positive
  have hJ : |f.J p| ≤ 1 := by
    change |k.q.J (k.F x)| ≤ 1
    rw [abs_of_pos h.point.valid.self_of_nhds.positive]
    exact d.upper
  have hdJ := directional j (f := f.J) (a.J.differentiableAt le_rfl)
  have hw := HasD.const p (vec j) w
  have hw₀ := le_refl ‖w‖
  have hs : |f.σ p| ≤ P := b.sigma.trans (mul_le_of_le_one_right hp d.small)
  have hh : P ≤ symbolCost P := by unfold symbolCost; nlinarith only [hp,sq_nonneg P]
  cases j with
  | t =>
    refine ⟨_,hdJ.smul hw,?_,?_⟩
    · exact (scalar_le hJ hw₀).trans
        (mul_le_mul_of_nonneg_right (b.one.trans hh) (norm_nonneg _))
    · rw [smul_zero,add_zero]
      exact (scalar_le (b.dJ .t (by nofun)) hw₀).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh he.le) (norm_nonneg _))
  | a =>
    have hσ := directional .a (f := f.σ) (a.drift.differentiableAt le_rfl)
    have hM := directional .a (f := f.M) (a.M.differentiableAt le_rfl)
    have hw' := HasD.const p (vec .a) w
    have hi : |f.J p * f.σ p| ≤ 1*P := by
      rw [abs_mul]
      exact mul_le_mul hJ hs (abs_nonneg _) zero_le_one
    have hds : |partialD .a f.J p • f.σ p + f.J p • partialD .a f.σ p| ≤
        P*(P*ε)+1*(P*ε) := by
      simpa only [Real.norm_eq_abs] using (norm_add_le_of_le
        (scalar_le b.dJa (show ‖f.σ p‖ ≤ P*ε by rw [Real.norm_eq_abs]; exact b.sigma))
        (scalar_le hJ (show ‖partialD .a f.σ p‖ ≤ P*ε by
          rw [Real.norm_eq_abs]; exact b.dSigma .a)))
    refine ⟨_,((hdJ.smul hσ).smul hw').add (hM.apply hw'),?_,?_⟩
    · refine (norm_add_le_of_le (scalar_le hi hw₀) (apply_le b.M hw₀)).trans ?_
      unfold symbolCost
      nlinarith only [norm_nonneg w,mul_nonneg hp (norm_nonneg w),
        mul_nonneg (sq_nonneg P) (norm_nonneg w)]
    · rw [smul_zero,add_zero,map_zero,add_zero]
      refine (norm_add_le_of_le (scalar_le hds hw₀) (apply_le (b.dM .a) hw₀)).trans ?_
      unfold symbolCost
      nlinarith only [mul_nonneg he.le (norm_nonneg w),mul_nonneg (mul_nonneg hp he.le) (norm_nonneg w)]
  | y i =>
    have hD := directional (.y i) (f := f.D i) ((a.D i).differentiableAt le_rfl)
    have hw' := HasD.const p (vec (.y i)) w
    refine ⟨_,hdJ.smul (hD.apply hw'),?_,?_⟩
    · refine (scalar_le hJ (apply_le (b.D i) hw₀)).trans ?_
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
    · rw [map_zero,add_zero]
      refine (norm_add_le_of_le (scalar_le (b.dJ (.y i) (by nofun)) (apply_le (b.D i) hw₀))
        (scalar_le hJ (apply_le (b.dD (.y i) i) hw₀))).trans ?_
      unfold symbolCost
      nlinarith only [mul_nonneg he.le (norm_nonneg w),mul_nonneg (mul_nonneg hp he.le) (norm_nonneg w)]

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.principal_derivative
