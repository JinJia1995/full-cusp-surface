import MHDFourCusp.SmallFrozenScale
import Coupling

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp Column

/-- Rescale the pieces presented to the test maps after the coefficient
hit, not the base-point projection itself. -/
def testPiecesScale (a b : ℝ) (e : Coupling.Pieces (Fin 2) State) :
    Coupling.Pieces (Fin 2) State where
  v := a • e.v
  compat i := a • e.compat i
  k i := b * e.k i

theorem tested_imageZ_scale (ε a b : ℝ) (c : Coeff)
    (e : Coupling.Pieces (Fin 2) State) :
    Coupling.imageZ (scaleCoeff ε c) (testPiecesScale a b e) =
      a • Coupling.imageZ c e := by
  have hc (i : Fin 2) : (scaleCoeff ε c).C i = c.C i := rfl
  have hM : (scaleCoeff ε c).M = c.M := rfl
  simp only [Coupling.imageZ, testPiecesScale, hc, hM, map_smul,
    ← Finset.smul_sum, ← smul_add]

theorem tested_imageB_scale (ε a b : ℝ) (h : b * ε = a) (c : Coeff)
    (e : Coupling.Pieces (Fin 2) State) (i : Fin 2) :
    Coupling.imageB (scaleCoeff ε c) (testPiecesScale a b e) i =
      a • Coupling.imageB c e i := by
  change c.M (a • e.compat i) - (b * e.k i) • (ε • c.R) =
    a • (c.M (e.compat i) - e.k i • c.R)
  rw [map_smul, smul_sub, smul_smul, smul_smul]
  rw [mul_right_comm b (e.k i) ε, h]

theorem tested_ehat_scale (ε a b : ℝ) (h : b * ε = a) (c : Coeff)
    (e : Column.Errors (Fin 2) State) (i : Fin 2) :
    (scaleCoeff ε c).ehat
      {e with k := fun i => b * e.k i, w := fun i => a • e.w i} i =
      a • c.ehat e i := by
  change a • e.w i - (b * e.k i) • (ε • c.V) = a • (e.w i - e.k i • c.V)
  rw [smul_sub, smul_smul, smul_smul]
  rw [mul_right_comm b (e.k i) ε, h]

end MHDFourCusp.MHD.PressureWord.SmallFrozen
#print axioms MHDFourCusp.MHD.PressureWord.SmallFrozen.tested_imageZ_scale
#print axioms MHDFourCusp.MHD.PressureWord.SmallFrozen.tested_imageB_scale
#print axioms MHDFourCusp.MHD.PressureWord.SmallFrozen.tested_ehat_scale
