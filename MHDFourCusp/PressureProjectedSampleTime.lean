import MHDFourCusp.PressureCoreProjection

/-! The fixed samples have the same time column as the physical
operator. This lets them reuse the exceptional spatial-hit estimate. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen)
open scoped ContDiff

theorem projected_time_column (e : Eigen) (z w : Q) :
    projectedOp e z (Pi.single none w) = (z.2.1.1 • w.2.2.1, 0) := by
  rw [projectedOp, ContinuousLinearMap.comp_apply, time_column, project_apply]
  rfl

theorem step_projected_sample_time {S : Point → Q} {x : Point} {e e' : Eigen}
    (hS : ContDiffAt ℝ ∞ S x)
    (hA : ContDiffAt ℝ ∞ (projectedOp e) (S x))
    (hP : ContDiffAt ℝ ∞ (operator e') (S x))
    (i : Index) (w : Q) :
    step i (projectedOp e ∘ S) x (Pi.single none w) =
      project (step i (operator e' ∘ S) x (Pi.single none w)) := by
  let a : Grad Q := Pi.single (none : Index) w
  have h (y : Point) : projectedOp e (S y) a = project (operator e' (S y) a) := by
    change projectedOp e (S y) (Pi.single none w) = _
    rw [projected_time_column]
    change _ = projectedOp e' (S y) (Pi.single none w)
    rw [projected_time_column]
  have hd₁ : DifferentiableAt ℝ (projectedOp e ∘ S) x :=
    (hA.comp x hS).differentiableAt (by simp)
  have hd₂ : DifferentiableAt ℝ (operator e' ∘ S) x :=
    (hP.comp x hS).differentiableAt (by simp)
  have v₁ := (PressureRows.HasD.eval hd₁ (Cartesian.e i)).linear
    (ContinuousLinearMap.apply ℝ Out a)
  have v₂ := ((PressureRows.HasD.eval hd₂ (Cartesian.e i)).linear
    (ContinuousLinearMap.apply ℝ Rows a)).linear project
  exact (v₁.congr (Filter.Eventually.of_forall h)).unique v₂

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.step_projected_sample_time
