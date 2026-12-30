import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! A translated-graph restart satisfies a normalized first-order
system. Its first clock derivative and one mixed derivative can be
estimated solely from the spatial jets of the restarted solution. -/
set_option autoImplicit false
noncomputable section
open Filter
open scoped ContDiff BigOperators Topology
namespace MHDFourCusp.TiltedDriftEstimate

variable {I X E : Type*} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def dirDeriv (F : X → E) (v : X) (z : X) : E := fderiv ℝ F z v

private theorem partial_differentiable {F : X → E} {z : X}
    (hs : ContDiffAt ℝ ∞ F z) (v : X) :
    DifferentiableAt ℝ (dirDeriv F v) z := by
  exact ((hs.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).clm_apply
    contDiffAt_const).differentiableAt (by simp)

private theorem partial_symm {F : X → E} {z : X} (hs : ContDiffAt ℝ ∞ F z)
    (v w : X) : dirDeriv (dirDeriv F v) w z = dirDeriv (dirDeriv F w) v z := by
  have hd := (hs.fderiv_right (by simp : (∞ : WithTop ℕ∞) + 1 ≤ ∞)).differentiableAt (by simp)
  unfold dirDeriv
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const w)]
  simpa using (hs.isSymmSndFDerivAt (by rw [show minSmoothness ℝ 2 = 2 by simp]; exact WithTop.coe_le_coe.mpr le_top) w v)

theorem clock_le (F : X → E) (A : I → E → E →L[ℝ] E)
    (d : I → X) (t z : X) (a b : ℝ) (ha : 0 ≤ a)
    (he : dirDeriv F t z = -(∑ i, A i (F z) (dirDeriv F (d i) z)))
    (hA : ∀ i, ‖A i (F z)‖ ≤ a) (hF : ∀ i, ‖dirDeriv F (d i) z‖ ≤ b) :
    ‖dirDeriv F t z‖ ≤ (Fintype.card I : ℝ) * (a*b) := by
  rw [he,norm_neg]
  refine (norm_sum_le _ _).trans ?_
  have h : ∀ i, ‖A i (F z) (dirDeriv F (d i) z)‖ ≤ a*b := fun i =>
    ((A i (F z)).le_opNorm _).trans (mul_le_mul (hA i) (hF i) (norm_nonneg _) ha)
  exact (Finset.sum_le_sum (fun i _ => h i)).trans_eq (by simp)

theorem mixed_le (F : X → E) (A : I → E → E →L[ℝ] E)
    (d : I → X) (t v z : X) (a a' b c : ℝ)
    (ha : 0 ≤ a) (ha' : 0 ≤ a') (hb : 0 ≤ b)
    (hs : ContDiffAt ℝ ∞ F z) (hAreg : ∀ i, DifferentiableAt ℝ (A i) (F z))
    (he : dirDeriv F t =ᶠ[𝓝 z] fun y => -(∑ i, A i (F y) (dirDeriv F (d i) y)))
    (hA : ∀ i, ‖A i (F z)‖ ≤ a)
    (hA' : ∀ i, ‖fderiv ℝ (A i) (F z)‖ ≤ a')
    (hF : ∀ i, ‖dirDeriv F (d i) z‖ ≤ b)
    (hv : ‖dirDeriv F v z‖ ≤ b)
    (hFF : ∀ i, ‖dirDeriv (dirDeriv F (d i)) v z‖ ≤ c) :
    ‖dirDeriv (dirDeriv F v) t z‖ ≤ (Fintype.card I : ℝ) * (a*c+a'*b*b) := by
  rw [partial_symm hs v t]
  let Q : I → X → E := fun i y => A i (F y) (dirDeriv F (d i) y)
  have hcomp (i : I) : DifferentiableAt ℝ (A i ∘ F) z :=
    (hAreg i).comp z (hs.differentiableAt (by simp))
  have hQ (i : I) : DifferentiableAt ℝ (Q i) z :=
    (hcomp i).clm_apply (partial_differentiable hs (d i))
  change ‖fderiv ℝ (dirDeriv F t) z v‖ ≤ _
  rw [Filter.EventuallyEq.fderiv_eq he, fderiv_neg,ContinuousLinearMap.neg_apply,norm_neg,
    fderiv_sum (fun i (_ : i ∈ Finset.univ) => hQ i),ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hi (i : I) : ‖fderiv ℝ (Q i) z v‖ ≤ a*c+a'*b*b := by
    change ‖fderiv ℝ (fun y => (A i ∘ F) y (dirDeriv F (d i) y)) z v‖ ≤ _
    rw [fderiv_clm_apply (hcomp i) (partial_differentiable hs (d i)),
      fderiv_comp z (hAreg i) (hs.differentiableAt (by simp)),
      ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,ContinuousLinearMap.comp_apply]
    apply (norm_add_le _ _).trans
    apply add_le_add
    · exact ((A i (F z)).le_opNorm _).trans
        (mul_le_mul (hA i) (hFF i) (norm_nonneg _) ha)
    · apply ((fderiv ℝ (A i) (F z) (fderiv ℝ F z v)).le_opNorm _).trans
      have hfirst : ‖fderiv ℝ (A i) (F z) (fderiv ℝ F z v)‖ ≤ a'*b :=
        ((fderiv ℝ (A i) (F z)).le_opNorm _).trans
          (mul_le_mul (hA' i) hv (norm_nonneg _) ha')
      exact mul_le_mul hfirst (hF i) (norm_nonneg _) (mul_nonneg ha' hb)
  exact (Finset.sum_le_sum (fun i _ => hi i)).trans_eq (by simp [mul_add])

end MHDFourCusp.TiltedDriftEstimate
#print axioms MHDFourCusp.TiltedDriftEstimate.clock_le
#print axioms MHDFourCusp.TiltedDriftEstimate.mixed_le
