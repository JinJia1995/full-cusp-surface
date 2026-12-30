import MHDFourCusp.RecoveryProductCoefficients

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Eigen)
open scoped ContDiff

theorem compact_operator_first (e : Eigen) {K : Set Q}
    (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ K,
      ‖operator e z‖ ≤ B ∧ ‖fderiv ℝ (operator e) z‖ ≤ B ∧
      ‖unitOp e z‖ ≤ B ∧ ‖fderiv ℝ (unitOp e) z‖ ≤ B := by
  let f := fun z : Q => ‖operator e z‖ + ‖fderiv ℝ (operator e) z‖ +
    ‖unitOp e z‖ + ‖fderiv ℝ (unitOp e) z‖
  have hf : ContinuousOn f K := by
    intro z hz
    have ho := op_smooth (hr z hz)
    have hu := unitOp_smooth (hr z hz)
    have ho' := ho.fderiv_right (m := ∞) (by simp)
    have hu' := hu.fderiv_right (m := ∞) (by simp)
    exact (((ho.continuousAt.norm.add ho'.continuousAt.norm).add hu.continuousAt.norm).add
      hu'.continuousAt.norm).continuousWithinAt
  obtain ⟨b,hb⟩ := (hK.image_of_continuousOn hf).bddAbove
  refine ⟨max 0 b, le_max_left _ _, ?_⟩
  intro z hz
  have hsum : f z ≤ max 0 b := (hb ⟨z,hz,rfl⟩).trans (le_max_right _ _)
  dsimp [f] at hsum
  have h₁ := norm_nonneg (operator e z)
  have h₂ := norm_nonneg (fderiv ℝ (operator e) z)
  have h₃ := norm_nonneg (unitOp e z)
  have h₄ := norm_nonneg (fderiv ℝ (unitOp e) z)
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

end MHDFourCusp.MHD.PressureWord.Recovery.Product
