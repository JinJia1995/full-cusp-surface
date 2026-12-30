import MHDFourCusp.FieldPropagated

/-!
# Cancellation between pressure normalization and the crossing of the selected wave
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}
variable {i j k : Family}

def mix (b : ℝ) (i : Family) :=
  ∑ j ∈ Finset.univ.erase i, A b i i j * proj b j / Δ b i j

theorem Shape.cancel_one (h : Shape V q) (hb : b ∈ fields) (ne : i ≠ j) :
    localTerm V q b i i j + localTerm V q b i j i + waveTerm V q b i i j =
      -(strength V q)*V q*2*proj b i * (A b i i j * proj b j / Δ b i j) := by
  rw [wave_formula hb,h.cross_self hb ne,localTerm,localTerm,row_other hb i i j ne,
    show c b j - c b i = -Δ b i j from (neg_sub _ _).symm]
  have hd := distinct_gap hb ne
  field_simp
  ring

theorem Shape.cancel_all (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    (∑ j ∈ Finset.univ.erase i, (localTerm V q b i i j + localTerm V q b i j i)) +
      (∑ j ∈ Finset.univ.erase i, waveTerm V q b i i j) =
      -(strength V q)*V q*2*proj b i * mix b i := by
  rw [← Finset.sum_add_distrib,mix,Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => h.cancel_one hb (Finset.mem_erase.mp hj).1.symm

theorem other_local (hb : b ∈ fields) (V : ℝ → ℝ) (q : ℝ) (i : Family) :
    (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, localTerm V q b i j k) =
      strength V q * V q * proj b i * Y₃ b i := by
  rw [Y₃,mul_neg,← neg_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have ne := (Finset.mem_erase.mp hk).1.symm
  rw [localTerm,row_other hb i j k ne]
  have hd := proj_pos b i
  have hg := distinct_gap hb ne
  field_simp
  ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.cancel_one
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.cancel_all
#print axioms MHDFourCusp.MHD.General.SingleBump.other_local
