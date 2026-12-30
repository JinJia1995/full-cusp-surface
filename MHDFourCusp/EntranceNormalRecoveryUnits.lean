import MHDFourCusp.PressureTop
import MHDFourCusp.RecoveryAmplitudeUnits
import MHDFourCusp.LowerMatrixUnits
import MHDFourCusp.SmallFrozenScale

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Eigen)

/-- Apply the exact amplitude covariance to the coefficients of the
actual pressure chart. No inverse amplitude occurs in the residual
state and source slots. -/
theorem recover_actual_normal_units (q : Chart) (p : Point) (e : Eigen)
    (ε : ℝ) (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (h : (symbols e).RegularAt (LowerMatrix.normalized ε (state q p)))
    (v : Normal.Tangent (Fin 2) State) (k : Fin 2 → Normal.Geometry (Fin 2))
    (s : Normal.State (Fin 2) State) :
    solve (Top.c q p) (v,k,s) =
      solve ((symbols e).coeff (LowerMatrix.normalized ε (state q p))) (v,ε • k,s) := by
  let z := LowerMatrix.normalized ε (state q p)
  have hz : SmallFrozen.scaleQ ε z = state q p := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (state q p)) = state q p
    rcases state q p with ⟨u,v,w⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
  have hc : Top.c q p = SmallFrozen.scaleCoeff ε ((symbols e).coeff z) := by
    have hh := SmallFrozen.coeff_scale he h
    change (symbols (e.scaled ε)).coeff (SmallFrozen.scaleQ ε z) = _ at hh
    rw [hz,← heq] at hh
    exact hh
  rw [hc]
  exact Recovery.recover_normal_units ((symbols e).coeff z) ε he v k s

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.recover_actual_normal_units
