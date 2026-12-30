import MHDFourCusp.SmallFrozenScale

/-! Total differentiation commutes with nonzero constant scaling.
This removes the extra smooth germ from the algebraic projected-operator
decomposition; it does not remove smoothness at the differentiation point. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp
open PressureRows (Eigen)

private theorem fderiv_smul_nonzero {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (x : E) {a : ℝ} (ha : a ≠ 0) :
    fderiv ℝ (fun y => a • f y) x = a • fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact fderiv_const_smul hf a
  · have hg : ¬ DifferentiableAt ℝ (fun y => a • f y) x := by
      intro hg
      have hi := hg.const_smul a⁻¹
      apply hf
      convert hi using 1
      funext y
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hg, smul_zero]

theorem fixed_vector_derivative_global (e : Eigen) (z : Q)
    {ε : ℝ} (he : ε ≠ 0) :
    fderiv ℝ (symbols (e.scaled ε)).R (Normal.Symbols.uk z) =
      ε • fderiv ℝ (symbols e).R (Normal.Symbols.uk z) :=
  fderiv_smul_nonzero (symbols e).R (Normal.Symbols.uk z) he

end MHDFourCusp.MHD.PressureWord

#print axioms MHDFourCusp.MHD.PressureWord.fixed_vector_derivative_global
