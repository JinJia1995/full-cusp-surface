import MHDFourCusp.TiltedCutoffSlope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform cutoffs for old sections with vanishing physical width

The two transition intervals each have length W/4. Their derivative cost
is independent of the distance between the walls and of their centre.
This matters when W itself tends to zero with the amplitude.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.TiltedCutoff
open Set Filter Topology
open scoped ContDiff
open Real (smoothTransition)

private theorem transition_bound :
    ∃ M ≥ (0:ℝ), ∀ x : ℝ, |deriv smoothTransition x| ≤ M := by
  have smooth : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨M,h⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (smooth.continuous_deriv (by simp)).continuousOn
  refine ⟨max 0 M,le_max_left _ _,?_⟩
  intro x
  rcases lt_or_ge x 0 with l|l
  · have eq : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds l] with z hz
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hz)
    rw [eq.deriv_eq,deriv_const,abs_zero]
    exact le_max_left _ _
  rcases le_or_gt x 1 with r|r
  · rw [← Real.norm_eq_abs]
    exact (h _ ⟨l,r⟩).trans (le_max_right _ _)
  · have eq : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds r] with z hz
      exact Real.smoothTransition.one_of_one_le (le_of_lt hz)
    rw [eq.deriv_eq,deriv_const,abs_zero]
    exact le_max_left _ _

/-- An explicit derivative bound before choosing the cut width. No
uniform lower bound for the width or the distance to the origin enters. -/
theorem shrinking_cutoff :
    ∃ C ≥ (0:ℝ), ∀ (c a W : ℝ), 0 < W →
      ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
        (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧
        (∀ x, |x-c| ≤ a → χ x = 1) ∧
        (∀ x, a+W/4 ≤ |x-c| → χ x = 0) ∧
        ∀ x, |deriv χ x| ≤ C/W := by
  obtain ⟨M,hM,bnd⟩ := transition_bound
  refine ⟨8*M,by positivity,?_⟩
  intro c a W hW
  let L := fun x : ℝ => (a+W/4+(x-c))/(W/4)
  let R := fun x : ℝ => (a+W/4-(x-c))/(W/4)
  let f := smoothTransition ∘ L
  let g := smoothTransition ∘ R
  have h : ContDiff ℝ ∞ smoothTransition := Real.smoothTransition.contDiff
  have lh : ContDiff ℝ ∞ L :=
    (contDiff_const.add (contDiff_id.sub contDiff_const)).div_const _
  have rh : ContDiff ℝ ∞ R :=
    (contDiff_const.sub (contDiff_id.sub contDiff_const)).div_const _
  have hf := h.comp lh
  have hg := h.comp rh
  have hw : 0 < W/4 := by positivity
  have hf' (x) : f x ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  have hg' (x) : g x ∈ Icc (0:ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  refine ⟨fun x => f x * g x,hf.mul hg,?_,?_,?_,?_⟩
  · intro x
    exact ⟨mul_nonneg (hf' x).1 (hg' x).1,
      (mul_le_of_le_one_left (hg' x).1 (hf' x).2).trans (hg' x).2⟩
  · intro x hx
    obtain ⟨lo,hi⟩ := abs_le.mp hx
    have l : 1 ≤ L x := (one_le_div hw).mpr (by linarith)
    have r : 1 ≤ R x := (one_le_div hw).mpr (by linarith)
    simp only [f,g,Function.comp_apply,Real.smoothTransition.one_of_one_le l,
      Real.smoothTransition.one_of_one_le r,one_mul]
  · intro x hx
    rcases le_abs.mp hx with l|r
    · have hR : R x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      simp only [g,Function.comp_apply,Real.smoothTransition.zero_of_nonpos hR,mul_zero]
    · have hL : L x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
      simp only [f,Function.comp_apply,Real.smoothTransition.zero_of_nonpos hL,zero_mul]
  · intro x
    have hL : HasDerivAt L (1/(W/4)) x :=
      (((hasDerivAt_id' x).sub_const c).const_add (a+W/4)).div_const _
    have hR : HasDerivAt R (-1/(W/4)) x :=
      (((hasDerivAt_id' x).sub_const c).const_sub (a+W/4)).div_const _
    have dF : HasDerivAt f (deriv smoothTransition (L x) * (1/(W/4))) x :=
      (h.differentiable (by simp) _).hasDerivAt.comp x hL
    have dG : HasDerivAt g (deriv smoothTransition (R x) * (-1/(W/4))) x :=
      (h.differentiable (by simp) _).hasDerivAt.comp x hR
    rw [(dF.mul dG).deriv]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_div (-1:ℝ) (W/4),abs_div (1:ℝ) (W/4),abs_neg,abs_one,abs_of_pos hw,
      abs_of_nonneg (hf' x).1,abs_of_nonneg (hg' x).1]
    refine (add_le_add
      (mul_le_of_le_one_right (by positivity) (hg' x).2)
      (mul_le_of_le_one_left (by positivity) (hf' x).2)).trans ?_
    refine (add_le_add (mul_le_mul_of_nonneg_right (bnd _) (by positivity))
      (mul_le_mul_of_nonneg_right (bnd _) (by positivity))).trans_eq ?_
    ring

end MHDFourCusp.TiltedCutoff
end
#print axioms MHDFourCusp.TiltedCutoff.shrinking_cutoff
