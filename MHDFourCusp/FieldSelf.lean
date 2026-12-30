import MHDFourCusp.FieldMoving

/-!
# Eliminating the diagonal row derivative
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

def N (b : ℝ) (i h : Family) := 2*A b i i h + A b i h i

def L (b : ℝ) (i : Family) := quadratic b i +
  ∑ h ∈ Finset.univ.erase i, N b i h * A b h i i / Δ b i h

theorem column_term (hb : b ∈ fields) (i : Family) :
    fderiv ℝ (eigenvalue i) (background b) (dCol b i) =
      (∑ j ∈ Finset.univ.erase i, A b j i i / Δ b i j * A b i j i)
        - E b i i i * genuine i (background b) := by
  rw [dCol_eq hb,map_add,map_sum,map_smul,smul_eq_mul,neg_mul,sub_eq_add_neg]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,← speed_A hb]
  rfl

/-- Formula for L_i obtained from the actual symbol and the normalized
rows. The unknown E_ii cancels between Dg_i[r_i] and g_i E_ii. -/
theorem self_interaction (hb : b ∈ fields) (i : Family) :
    dG b i + genuine i (background b)*E b i i i = L b i := by
  rw [moving_derivative hb,column_term hb,fixed_hessian hb,Finset.mul_sum,L]
  have e :
      (∑ j ∈ Finset.univ.erase i, 2*(A b i i j / Δ b i j * A b j i i)) +
      (∑ j ∈ Finset.univ.erase i, A b j i i / Δ b i j * A b i j i) =
      ∑ j ∈ Finset.univ.erase i, N b i j * A b j i i / Δ b i j := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by unfold N; ring
  rw [← e]
  ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.column_term
#print axioms MHDFourCusp.MHD.General.SingleBump.self_interaction
