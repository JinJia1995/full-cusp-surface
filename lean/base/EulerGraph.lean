import EulerNormal
import EulerMatrices

/-!
# The Euler symbol in graph coordinates

The normal matrix is obtained from the longitudinal matrix by subtracting
a linear combination of the transverse matrices and a scalar multiple of
the identity. Each term is self-adjoint for the same Euclidean form.
Adding back the two subtracted terms recovers the longitudinal matrix.
-/
namespace Cusp.Euler
open Frame
noncomputable section

variable {n : ℕ}

def bilinear (n : ℕ) : State n →ₗ[ℝ] State n →ₗ[ℝ] ℝ := innerₗ (State n)

theorem bilinear_apply (v w : State n) : bilinear n v w = B n v w := rfl

theorem matrix_adj (κ s : ℝ) (p : State n × (Fin n → ℝ)) (v w : State n) :
    B n (matrix κ s p v) w = B n v (matrix κ s p w) := by
  simp only [matrix, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, map_sub, map_sum,
    map_smul, C_adj]

theorem laws (κ s : ℝ) (K : Set (Q (Fin n) (State n))) :
    StripNorm.SymbolLaws (symbols n κ s) (fun _ => B n) (C κ 0) K := by
  constructor
  · intro q _ p
    simp only [symbols,matrix,sub_add_cancel]
  · intro q _ i v w
    exact (C_adj κ i.succ q.1 v w).symm.trans (B_symm _ _)

end
end Cusp.Euler
