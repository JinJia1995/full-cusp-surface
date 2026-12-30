import MHDFourCusp.TiltedColumnScale
import MHDFourCusp.TiltedTestCovariance

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open SmallFrozen (scaleCoeff)
local notation "B" => PressureRows.Bundle
abbrev TestBlock := State × B

def rowsFinePieces (r : Rows) : Coupling.Pieces (Fin 2) State :=
  ⟨r.2.1.1, r.2.1.2.1, r.2.1.2.2⟩

def frozenFineTest (c : SmallFrozen.Coeff) (r : Rows) : TestBlock :=
  (Coupling.imageZ c (rowsFinePieces r), fun i => Coupling.imageB c (rowsFinePieces r) i)

def frozenRoughTest (c : SmallFrozen.Coeff) (r : Rows) : TestBlock :=
  let f := fun i => c.ehat (extract r) i
  (∑ i, c.C i (f i), f)

theorem row_fine_pieces_scale (a b : ℝ) (r : Rows) :
    rowsFinePieces (scaleRows a b r) = SmallFrozen.testPiecesScale a b (rowsFinePieces r) := rfl

theorem row_frozen_fine_scale (ε a b : ℝ) (hab : b * ε = a) (c : SmallFrozen.Coeff) (r : Rows) :
    frozenFineTest (scaleCoeff ε c) (scaleRows a b r) = a • frozenFineTest c r := by
  apply Prod.ext
  · exact SmallFrozen.tested_imageZ_scale ε a b c (rowsFinePieces r)
  · funext i
    exact SmallFrozen.tested_imageB_scale ε a b hab c (rowsFinePieces r) i

theorem row_frozen_rough_scale (ε a b : ℝ) (hab : b * ε = a) (c : SmallFrozen.Coeff) (r : Rows) :
    frozenRoughTest (scaleCoeff ε c) (scaleRows a b r) = a • frozenRoughTest c r := by
  have h (i : Fin 2) : (scaleCoeff ε c).ehat (extract (scaleRows a b r)) i =
      a • c.ehat (extract r) i :=
    SmallFrozen.tested_ehat_scale ε a b hab c (extract r) i
  have hc (i : Fin 2) : (scaleCoeff ε c).C i = c.C i := rfl
  apply Prod.ext
  · simp only [frozenRoughTest, h, hc, map_smul, ← Finset.smul_sum, Prod.smul_fst]
  · funext i
    exact h i

end MHDFourCusp.MHD.PressureWord.Recovery.Product
