import MHDFourCusp.GeneralParityState
import MHDFourCusp.GeneralPhysicalVariation

/-!
# Odd velocity and even entropy and induction in a nonplanar perturbation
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

def harmonic (j : Fin 3) (θ : ℝ) : State :=
  Real.sin θ • EuclideanSpace.single (v 0) 1 +
    (Real.sin θ)^2 • (EuclideanSpace.single S 1 + EuclideanSpace.single (mag j) 1)

/-- The induction in each transverse slot is independent of its own coordinate. -/
def symmetricWave (z : Space) : State :=
  Bump.ψ (z 0) • (harmonic 2 (z 1) + harmonic 1 (z 2))

theorem harmonic_reverse (j : Fin 3) (θ : ℝ) :
    reverseState (harmonic j (-θ)) = harmonic j θ := by
  have vel : reverseState (EuclideanSpace.single (v 0) 1) = -EuclideanSpace.single (v 0) 1 := by
    apply PiLp.ext
    rintro (_ | i | i | _)
    · change EuclideanSpace.single (v 0) (1:ℝ) p = -EuclideanSpace.single (v 0) (1:ℝ) p
      simp [EuclideanSpace.single_apply,p,v]
    · rfl
    · change EuclideanSpace.single (v 0) (1:ℝ) (mag i) = -EuclideanSpace.single (v 0) (1:ℝ) (mag i)
      simp [EuclideanSpace.single_apply,mag,v]
    · change EuclideanSpace.single (v 0) (1:ℝ) S = -EuclideanSpace.single (v 0) (1:ℝ) S
      simp [EuclideanSpace.single_apply,S,v]
  have rest := fixed (U := EuclideanSpace.single S 1 + EuclideanSpace.single (mag j) 1)
    (by intro k; simp [PiLp.add_apply,EuclideanSpace.single_apply,S,mag,v])
  rw [harmonic,harmonic,map_add,map_smul,map_smul,vel,rest,Real.sin_neg,neg_sq,neg_smul,smul_neg,
    neg_neg]

theorem symmetricWave_reverse (z : Space) : reverseState (symmetricWave (-z)) = symmetricWave z := by
  simp only [symmetricWave,Pi.neg_apply,Bump.even,map_smul,map_add,harmonic_reverse]

theorem symmetricWave_smooth : ContDiff ℝ ∞ symmetricWave := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun z : Space => z i) := contDiff_apply ℝ ℝ i
  have m (i j : Fin 3) : ContDiff ℝ ∞ (fun z : Space => harmonic j (z i)) :=
    ((h i).sin.smul contDiff_const).add (((h i).sin.pow 2).smul contDiff_const)
  exact (Bump.smooth.comp (h 0)).smul ((m 1 2).add (m 2 1))

theorem symmetricWave_periodic : GraphStep.Periods symmetricWave := by
  intro i z
  fin_cases i <;> simp [symmetricWave,harmonic,Pi.single_apply,Real.sin_add_two_pi]

theorem symmetricWave_supported (z : Space) (hz : 1 < |z 0|) : symmetricWave z = 0 := by
  rw [symmetricWave,Bump.outside hz.le,zero_smul]

theorem symmetricWave_slide (j : Fin 3) (z : Space) (a : ℝ) :
    symmetricWave (z + a • spatialAxis j) (mag j) = symmetricWave z (mag j) := by
  fin_cases j <;> simp [symmetricWave,spatialAxis,Pi.single_apply,harmonic,PiLp.add_apply,
    PiLp.smul_apply,EuclideanSpace.single_apply,v,S,mag]

theorem symmetricWave_div (z : Space) : Divergence.datumDiv symmetricWave z = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  change fderiv ℝ symmetricWave z (spatialAxis j) (mag j) = 0
  rw [← Solenoidal.component_derivative symmetricWave_smooth j j z,Chain.directional]
  have hf := (Solenoidal.component_smooth j symmetricWave_smooth).differentiable (by simp) z
  rw [← hf.lineDeriv_eq_fderiv,lineDeriv]
  have eq : (fun a : ℝ => Solenoidal.component j symmetricWave (z + a • spatialAxis j)) =
      fun _ => symmetricWave z (mag j) := funext (symmetricWave_slide j z)
  rw [eq,deriv_const]

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.harmonic_reverse
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_reverse
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_smooth
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_periodic
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_supported
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_slide
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_div
