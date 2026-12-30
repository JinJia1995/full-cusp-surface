import MHDFourCusp.GeneralPhysicalWaves

/-!
# A pointwise transverse variation test on the physical Cauchy trace
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace
variable {N : ℕ} {D : ℝ}
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

open Cusp.FullCover (Angles)

def quarter (j : Fin 2) : Angles := Pi.single j (Real.pi/2)

def opposite (j : Fin 2) : Fin 3 := if j = 0 then 2 else 1

/-- Test one coordinate at a time, with every other coordinate fixed. -/
def TransverseChange (W : Angles → State) : Prop :=
  ∀ j : Fin 2, W 0 (v 0) < W (quarter j) (v 0) ∧ W 0 S < W (quarter j) S ∧
     W 0 (mag (opposite j)) < W (quarter j) (mag (opposite j))

theorem wave_zero : crossWave (Cartesian.joinSpace 2 (0,0)) = 0 := by
  have eq : Cartesian.joinSpace 2 (0,0) = (0 : Space) := by
    funext j
    cases j using Fin.cases with
    | zero => exact Cartesian.joinSpace_zero _
    | succ k => exact Cartesian.joinSpace_succ _ k
  rw [eq]
  simp [crossWave]

theorem wave_quarter (j : Fin 2) :
    crossWave (Cartesian.joinSpace 2 (0,quarter j)) = Bump.ψ 0 • pulse (opposite j) := by
  have eq (i : Fin 2) : Cartesian.joinSpace 2 (0,quarter j) i.succ = quarter j i :=
    Cartesian.joinSpace_succ _ _
  rw [crossWave,Cartesian.joinSpace_zero,show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl,
    show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl,eq,eq]
  fin_cases j <;> simp [quarter,opposite,Pi.single_apply]

theorem wave_changes (b : State) {a : ℝ} (ha : 0 < a) :
    TransverseChange (fun y => b + a • crossWave (Cartesian.joinSpace 2 (0,y))) := by
  intro j
  have hp := Bump.positive (x := 0) (by simp)
  simp only [wave_zero,wave_quarter]
  simp [pulse,PiLp.smul_apply,PiLp.add_apply,
    EuclideanSpace.single_apply,v,S,mag,ha,hp,mul_pos ha hp]

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.wave_zero
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.wave_quarter
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.wave_changes
