import MHDFourCusp.FieldTable

/-!
# Isolating the selected row in the six unordered pairs
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

def three (i : Family) (F : Family → Family → ℝ) :=
  F (others i 0) (others i 1) + F (others i 0) (others i 2) + F (others i 1) (others i 2)

theorem split_matrix (F : Family → Family → ℝ) (i : Family) :
    ∑ j, ∑ k, F j k =
      F i i + (∑ h ∈ Finset.univ.erase i, (F i h + F h i)) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, F j k := by
  have e (j : Family) := (Finset.add_sum_erase Finset.univ (F j) (Finset.mem_univ i)).symm
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),e i]
  simp_rw [e]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  ring

theorem split_pairs (F : Family → Family → ℝ) (i : Family)
    (zero : ∀ j, F j j = 0) (sym : ∀ j k, F j k = F k j) :
    (∑ j, ∑ k with j < k, F j k) =
      (∑ j ∈ Finset.univ.erase i, F i j) + three i F := by
  have e : ∑ j, ∑ k, F j k = 2 * ∑ j, ∑ k with j < k, F j k := by
    rw [Interaction.sum_pairs _ zero,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [sym k j,two_mul]
  have d : (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, F j k) =
      2 * three i F := by
    simp_rw [sum_others,zero]
    unfold three
    linarith only [sym (others i 0) (others i 1),sym (others i 0) (others i 2),
      sym (others i 1) (others i 2)]
  have u : (∑ h ∈ Finset.univ.erase i, (F i h + F h i)) =
      2*∑ h ∈ Finset.univ.erase i, F i h := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [sym j i,two_mul]
  rw [split_matrix F i,d,u,zero] at e
  linarith only [e]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.split_matrix
#print axioms MHDFourCusp.MHD.General.SingleBump.split_pairs
