import MHDFourCusp.GeneralParityMatched
import MHDFourCusp.GeneralParityVariation

/-!
# Central symmetry of the full Cauchy datum on the cylinder
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.EqualRates
open Cusp Set Filter Topology
open FullCover (Angles)
open Parity (SymmetricDatum reverseState fixed)
open PressureEnergy (Space)
open CartesianEnergy.Sobolev (symmetricWave symmetricWave_reverse)
open scoped ContDiff

theorem invert_join (x : ℝ) (y : Angles) :
    Cartesian.joinSpace 2 (-x,-y) = -Cartesian.joinSpace 2 (x,y) := by
  funext j
  cases j using Fin.cases <;> simp only [Cartesian.joinSpace_zero,Cartesian.joinSpace_succ,Pi.neg_apply]

theorem symmetric_datum (b : ↥fields) (ε : ℝ) {f : Space → State}
    (h : ∀ z, reverseState (f (-z)) = f z) :
    SymmetricDatum (cauchyDatum b (pulse even b) ε f) := by
  intro x y
  simp only [cauchyDatum,CartesianEnergy.asDatum,datum,data,Cartesian.joinSpace_zero,map_add,map_smul,
    fixed (background_v b),reverse_pulse,invert_join,h]

theorem symmetric_wave (b : ↥fields) (ε a : ℝ) :
    SymmetricDatum (cauchyDatum b (pulse even b) ε (a • symmetricWave)) := by
  apply symmetric_datum
  intro z
  rw [Pi.smul_apply,map_smul,symmetricWave_reverse,Pi.smul_apply]

end MHDFourCusp.MHD.General.EqualRates
end
#print axioms MHDFourCusp.MHD.General.EqualRates.invert_join
#print axioms MHDFourCusp.MHD.General.EqualRates.symmetric_datum
#print axioms MHDFourCusp.MHD.General.EqualRates.symmetric_wave
