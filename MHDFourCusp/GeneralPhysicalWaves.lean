import MHDFourCusp.GeneralPhysicalEmbedding
import MHDFourCusp.Bump
import MHDFourCusp.TiltedRestart27Flux

/-!
# A localized velocity, entropy and solenoidal magnetic perturbation in both transverse directions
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

/-- A velocity and an entropy increment together with the indicated magnetic component. -/
def pulse (j : Fin 3) : State :=
  EuclideanSpace.single (v 0) 1 + EuclideanSpace.single S 1 + EuclideanSpace.single (mag j) 1

/-- The magnetic components in slots 1 and 2 depend on the opposite transverse
coordinate. All the components have longitudinal support in [-1,1]. -/
def crossWave (z : Space) : State :=
  Bump.ψ (z 0) • (Real.sin (z 1) • pulse 2 + Real.sin (z 2) • pulse 1)

theorem crossWave_smooth : ContDiff ℝ ∞ crossWave := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun z : Space => z i) := contDiff_apply ℝ ℝ i
  exact (Bump.smooth.comp (h 0)).smul
    (((h 1).sin.smul contDiff_const).add ((h 2).sin.smul contDiff_const))

theorem crossWave_periodic : GraphStep.Periods crossWave := by
  intro i z
  fin_cases i <;> simp [crossWave,Pi.single_apply,Real.sin_add_two_pi]

theorem crossWave_supported (z : Space) (hz : 1 < |z 0|) : crossWave z = 0 := by
  rw [crossWave,Bump.outside hz.le,zero_smul]

theorem crossWave_slide (j : Fin 3) (z : Space) (a : ℝ) :
    crossWave (z + a • spatialAxis j) (mag j) = crossWave z (mag j) := by
  fin_cases j <;> simp [crossWave,spatialAxis,Pi.single_apply,pulse,PiLp.add_apply,
    PiLp.smul_apply,EuclideanSpace.single_apply,v,S,mag]

theorem crossWave_div (z : Space) : Divergence.datumDiv crossWave z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  change fderiv ℝ crossWave z (spatialAxis j) (mag j) = 0
  rw [← Solenoidal.component_derivative crossWave_smooth j j z,Chain.directional]
  have hf := (Solenoidal.component_smooth j crossWave_smooth).differentiable (by simp) z
  rw [← hf.lineDeriv_eq_fderiv,lineDeriv]
  have eq : (fun a : ℝ => Solenoidal.component j crossWave (z + a • spatialAxis j)) =
      fun _ => crossWave z (mag j) := funext (crossWave_slide j z)
  rw [eq,deriv_const]

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_smooth
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_periodic
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_supported
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_slide
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_div
