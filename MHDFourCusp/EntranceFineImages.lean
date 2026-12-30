import MHDFourCusp.EntranceFineSourceSplit

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Axis)
open scoped ContDiff

private theorem imageZ_add_rows (c : TimeCoeff) (u w : Block) :
    Coupling.imageZ c (pieces (u+w)) = Coupling.imageZ c (pieces u)+Coupling.imageZ c (pieces w) := by
  simp [Coupling.imageZ, pieces, map_add, Finset.sum_add_distrib]
  abel

private theorem imageB_add_rows (c : TimeCoeff) (u w : Block) (i : Axis) :
    Coupling.imageB c (pieces (u+w)) i = Coupling.imageB c (pieces u) i+Coupling.imageB c (pieces w) i := by
  simp [Coupling.imageB, pieces, map_add, add_smul]
  abel

private theorem imageZ_scale_rows (c : TimeCoeff) (u : Block) (a : ℝ) :
    Coupling.imageZ c (pieces (a • u)) = a • Coupling.imageZ c (pieces u) := by
  simp [Coupling.imageZ, pieces, map_smul, Finset.smul_sum, smul_add]

private theorem imageB_scale_rows (c : TimeCoeff) (u : Block) (a : ℝ) (i : Axis) :
    Coupling.imageB c (pieces (a • u)) i = a • Coupling.imageB c (pieces u) i := by
  simp [Coupling.imageB, pieces, map_smul, smul_sub, mul_smul]

/-- Take both tested fine images of the same commuted row before any
estimate. The exact split from entrance_actual_fine_split feeds this
identity with its explicit (not reconstructed) remainder. -/
theorem entrance_fine_split_images (c : TimeCoeff) (u rem : Block)
    (g comp : ℝ) (f : Coupling.Pieces (Fin 2) State)
    (h : g • u = comp • fineTuple f + rem) :
    g • Coupling.imageZ c (pieces u) =
      comp • Coupling.imageZ c f + Coupling.imageZ c (pieces rem) ∧
    ∀ i, g • Coupling.imageB c (pieces u) i =
      comp • Coupling.imageB c f i + Coupling.imageB c (pieces rem) i := by
  have hF : pieces (fineTuple f) = f := by cases f; rfl
  constructor
  · rw [← imageZ_scale_rows, h, imageZ_add_rows, imageZ_scale_rows, hF]
  · intro i
    rw [← imageB_scale_rows, h, imageB_add_rows, imageB_scale_rows, hF]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_fine_split_images
