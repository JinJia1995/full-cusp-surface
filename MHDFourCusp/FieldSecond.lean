import MHDFourCusp.FieldEigen

/-!
# Second derivative in a fixed column direction
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

def quadratic (b : ℝ) (i : Family) := row b i (secondAction b i i)

theorem second_identity (hb : b ∈ fields) (i : Family) :
    hess b i i = quadratic b i +
      2*dRow b i i (firstAction b i i - dSpeed b i i • col b i) := by
  have g := (action_twice hb i i).sub ((speed_twice hb i i).scale (col b i))
  have e := (((row_twice hb i i).apply g).zero (residual_zero hb i i i)).2
  simp only [Function.comp_apply,line,variation_zero,col,column_eigen i (background_oblique hb),
    sub_self,map_zero,map_sub,map_smul,smul_eq_mul,magnetosonicRow_pair i i (background_oblique hb),
    if_true,mul_one] at e
  rw [quadratic,row,col,map_sub,map_smul,smul_eq_mul]
  linarith only [e]

theorem fixed_hessian (hb : b ∈ fields) (i : Family) :
    hess b i i = quadratic b i +
      2*∑ j ∈ Finset.univ.erase i, A b i i j / Δ b i j * A b j i i := by
  have hs : firstAction b i i - dSpeed b i i • col b i =
      ∑ j ∈ Finset.univ.erase i, A b j i i • col b j := by
    rw [speed_A hb,sub_eq_iff_eq_add,Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    exact PlaneBlock.decompose (background_oblique hb) (background_mag2 b) (first_mem b i i)
  rw [second_identity hb,hs,map_sum]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [map_smul,smul_eq_mul,mul_comm,← row_other hb i i j (Finset.mem_erase.mp hj).1.symm]
  rfl

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.second_identity
#print axioms MHDFourCusp.MHD.General.SingleBump.fixed_hessian
