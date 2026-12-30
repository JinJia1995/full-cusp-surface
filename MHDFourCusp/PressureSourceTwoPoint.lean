import MHDFourCusp.PressureCommutator
import MHDFourCusp.PressureErrorProject
import MHDFourCusp.PressureProjectedTwoPoint

/-! Apply the two-sample identity to the actual MHD source. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen Chart)
open scoped ContDiff

theorem source_two_point {e : Eigen} {q : Chart} {x : Point} {ε : ℝ}
    (he : ε ≠ 0) (hq : Smooth q x) (hqε : q.e = e.scaled ε) (α : Word) :
    ((source q α x).v, (source q α x).compat) =
      (2-ε) • error α (projectedOp (e.scaled 1))
        (projectedForceAt (e.scaled 1)) (state q) x +
      (ε-1) • error α (projectedOp (e.scaled 2))
        (projectedForceAt (e.scaled 2)) (state q) x -
      poleCoeff ε • terms 1 α (badOp e ∘ state q) (gradient (state q)) x := by
  unfold source
  rw [← project_apply]
  have hp := error_project hq.packed (op_smooth hq.regular)
    (forcing_smooth hq.regular) project α
  change project (error α (operator q.e) (forcing q.e) (state q) x) =
    error α (projectedOp q.e) (projectedForceAt q.e) (state q) x at hp
  rw [hp, hqε]
  have hrε : (symbols (e.scaled ε)).RegularAt (state q x) := by
    rw [← hqε]
    exact hq.regular
  have hr : (symbols e).RegularAt (state q x) := by
    refine ⟨?_,hrε.Λ,hrε.M,hrε.D⟩
    have h := hrε.R.const_smul ε⁻¹
    change ContDiffAt ℝ ∞ (fun w => ε⁻¹ • (ε • e.vector w))
      (Normal.Symbols.uk (state q x)) at h
    simpa only [smul_smul, inv_mul_cancel₀ he, one_smul] using h
  exact projected_error_two_point he hq.packed hr α

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.source_two_point
