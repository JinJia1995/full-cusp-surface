import MHDFourCusp.FieldEigen

/-!
# The derivative of a normalized moving eigenvector
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

theorem dCol_mem (hb : b ∈ fields) (i : Family) :
    dCol b i ∈ PlaneBlock.tangent := by
  have h (k : Slot) (zero : ∀ t, column i (line b i t) k = 0) : dCol b i k = 0 := by
    have t := (coord k).hasFDerivAt.comp_hasDerivAt 0 (column_change hb i)
    exact t.unique ((hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall zero))
  have m (t : ℝ) := (PlaneBlock.mem_tangent _).mp
    (PlaneBlock.column_mem i (line_plane b i t).2.2.2)
  exact ⟨h _ (fun t => (m t).1),h _ (fun t => (m t).2.1),
    h _ (fun t => (m t).2.2.1),h _ (fun t => (m t).2.2.2)⟩

theorem dCol_row (hb : b ∈ fields) (i j : Family) :
    row b j (dCol b i) = -E b j i i := by
  have hd := (row_twice hb j i).first.clm_apply (column_change hb i)
  have e := hd.unique ((hasDerivAt_const _ (if j = i then (1:ℝ) else 0)).congr_of_eventuallyEq
    ((variation_oblique i (background_oblique hb)).mono fun t ht =>
      magnetosonicRow_pair j i ht))
  simp only [Function.comp_apply,line,variation_zero] at e
  exact eq_neg_of_add_eq_zero_right e

theorem dCol_other (hb : b ∈ fields) (i j : Family) (h : i ≠ j) :
    row b j (dCol b i) = A b j i i / Δ b i j := by
  rw [dCol_row hb,row_other hb j i i h.symm,Δ,Δ,← neg_sub (c b i) (c b j),
    div_neg,neg_neg]

theorem dCol_eq (hb : b ∈ fields) (i : Family) :
    dCol b i = (∑ j ∈ Finset.univ.erase i, (A b j i i / Δ b i j) • col b j) +
      (-E b i i i) • col b i := by
  calc
    _ = ∑ j, row b j (dCol b i) • col b j :=
      PlaneBlock.decompose (background_oblique hb) (background_mag2 b) (dCol_mem hb i)
    _ = _ := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),dCol_row hb i i]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [dCol_other hb i j (Finset.mem_erase.mp hj).1.symm]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.dCol_mem
#print axioms MHDFourCusp.MHD.General.SingleBump.dCol_row
#print axioms MHDFourCusp.MHD.General.SingleBump.dCol_other
#print axioms MHDFourCusp.MHD.General.SingleBump.dCol_eq
