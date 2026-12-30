import MHDFourCusp.GeneralParityWave
import MHDFourCusp.GeneralPhysicalRay

/-!
# Testing a symmetric pulse against both transverse quarter-period shifts
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology
open PressureEnergy (Space)
open FullCover (Angles)
open General.Parity (reverseState fixed)
open scoped ContDiff
variable {N : ℕ}
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

theorem symmetricWave_zero : symmetricWave (Cartesian.joinSpace 2 (0,0)) = 0 := by
  have eq : Cartesian.joinSpace 2 (0,0) = (0 : Space) := by
    funext j
    cases j using Fin.cases with
    | zero => exact Cartesian.joinSpace_zero _
    | succ k => exact Cartesian.joinSpace_succ _ k
  rw [eq]
  simp [symmetricWave,harmonic]

theorem symmetricWave_quarter (j : Fin 2) :
    symmetricWave (Cartesian.joinSpace 2 (0,quarter j)) = Bump.ψ 0 • pulse (opposite j) := by
  have eq (i : Fin 2) : Cartesian.joinSpace 2 (0,quarter j) i.succ = quarter j i :=
    Cartesian.joinSpace_succ _ _
  rw [symmetricWave,Cartesian.joinSpace_zero,show (1 : Fin 3) = Fin.succ (0 : Fin 2) from rfl,
    show (2 : Fin 3) = Fin.succ (1 : Fin 2) from rfl,eq,eq]
  fin_cases j <;> simp [harmonic,quarter,opposite,Pi.single_apply,pulse,add_assoc]

theorem symmetricWave_changes (b : State) {a : ℝ} (ha : 0 < a) :
    TransverseChange (fun y => b + a • symmetricWave (Cartesian.joinSpace 2 (0,y))) := by
  intro j
  have h := wave_changes b ha j
  simp only [wave_zero,wave_quarter] at h
  simpa only [symmetricWave_zero,symmetricWave_quarter] using h

theorem symmetricWave_ray (hN : 2 ≤ N) :
    ∃ Z : H N, ∀ a : ℝ, a • Z ∈ supported N 2 ∧
      representative (embed N (a • Z)) = a • symmetricWave ∧ (0 < a → a • Z ≠ 0) := by
  obtain ⟨Z,⟨hs,he,_⟩,_⟩ := supported_test hN (D := 2) symmetricWave_smooth symmetricWave_periodic
    (fun z hz => symmetricWave_supported z ((by norm_num : (1:ℝ) < 2).trans hz)) symmetricWave_div
  refine ⟨Z,fun a => ?_⟩
  have scale (r : ℝ) : representative (embed N (r • Z)) = r • symmetricWave := by
    rw [representative_smul hN,he]
  refine ⟨(supported N 2).smul_mem a hs,scale a,?_⟩
  intro ha zero
  have eq : a • symmetricWave = (0 : Space → State) := by
    rw [← scale,zero,← zero_smul ℝ Z,scale,zero_smul]
  have lt := (symmetricWave_changes 0 ha 0).1
  have hz (z : Space) : a • symmetricWave z = 0 := congrFun eq z
  simp only [hz,zero_add,lt_self_iff_false] at lt

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_zero
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_quarter
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_changes
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_ray
