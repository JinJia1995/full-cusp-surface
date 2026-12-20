import FriedrichsEuclideanForm
import Mathlib.Analysis.InnerProductSpace.Dual

namespace Cusp.LocalConstruction
open scoped InnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def rieszInverse : NormedSpace.Dual ℝ E →L[ℝ] E :=
  (InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap

def metricOperator : Cusp.LocalEnergy.Form E →L[ℝ] (E →L[ℝ] E) :=
  ContinuousLinearMap.compL ℝ E (NormedSpace.Dual ℝ E) E (rieszInverse (E := E))

@[simp] theorem metricOperator_inner (B : Cusp.LocalEnergy.Form E) (v w : E) :
    ⟪metricOperator B v, w⟫_ℝ = B v w :=
  InnerProductSpace.toDual_symm_apply

theorem norm_metricOperator (B : Cusp.LocalEnergy.Form E) :
    ‖metricOperator B‖ = ‖B‖ := by
  have eq (v : E) : ‖metricOperator B v‖ = ‖B v‖ :=
    (InnerProductSpace.toDual ℝ E).symm.norm_map (B v)
  apply le_antisymm
  · apply ContinuousLinearMap.opNorm_le_bound (metricOperator B) (norm_nonneg B)
    intro v
    rw [eq v]
    exact B.le_opNorm v
  · apply ContinuousLinearMap.opNorm_le_bound B (norm_nonneg (metricOperator B))
    intro v
    rw [← eq v]
    exact (metricOperator B).le_opNorm v

theorem metricOperator_lipschitz : LipschitzWith 1 (metricOperator (E := E)) := by
  apply (lipschitzWith_iff_norm_sub_le (f := metricOperator (E := E))).mpr
  intro A B
  rw [← map_sub, norm_metricOperator]
  simp

theorem metricOperator_mul_selfadjoint (B : Cusp.LocalEnergy.Form E) (A : E →L[ℝ] E)
    (hB : ∀ v w, B v w = B w v) (hA : ∀ v w, B (A v) w = B v (A w))
    (v w : E) :
    ⟪metricOperator B (A v), w⟫_ℝ = ⟪v, metricOperator B (A w)⟫_ℝ := by
  calc
    _ = B (A v) w := metricOperator_inner B (A v) w
    _ = B v (A w) := hA v w
    _ = B (A w) v := hB v (A w)
    _ = ⟪metricOperator B (A w), v⟫_ℝ := (metricOperator_inner B (A w) v).symm
    _ = _ := real_inner_comm v (metricOperator B (A w))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.norm_metricOperator
#print axioms Cusp.LocalConstruction.metricOperator_mul_selfadjoint
#print axioms Cusp.LocalConstruction.metricOperator_lipschitz
