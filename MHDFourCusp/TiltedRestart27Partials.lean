import MHDFourCusp.TiltedRestart27PhysicalAxes
import MHDFourCusp.TiltedMovingPoleLaw

/-!
# The spacing really is the derivative of the longitude

Values and derivatives are taken within the full incoming strip.
For the angular components of the normal the differentiation holds
physical time fixed, not time measured from the moving upper face.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (slab open_sub_closed)
open PressureWord.Top.Joint.Fiber.Lifted (row)
open PressureWord.Top.Joint (clockFactor fastFactor clockFactor_pos)
open PressureWord.Sobolev (poleMatrix)
open FullAtlas (event)
open CubeTrace (signedRealCubeRoot)
open PressureWord.Top.Joint.Fiber.Lifted (readSpacing)
open PressureWord.Top.Joint.Fiber.Roof (angle_in unique_closed)
open PressureRows (Eigen)
open PressureWord.Top.Joint.Fiber.Wave (physicalColumn groupVelocity homogeneous unit relative alfvenSq symbol)

variable {P₀ : Problem 2 State}

theorem chart_partials {T : Angles → ℝ} {r δ : ℝ} {e : Eigen}
    {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
    (hδ : 0 < δ)
    (sf : ContDiffOn ℝ 10 F (closedStrip (-r) r δ))
    (sg : ContDiffOn ℝ 10 G (closedStrip (-r) r δ))
    (axis : ∀ y ∈ closedStrip (-r) r δ, ∀ p,
      fderivWithin ℝ Φ (closedStrip (-r) r δ) y p = row e (F y) (shiftRate T y.2.1 p) ∧
      fderivWithin ℝ F (closedStrip (-r) r δ) y p = G y (shiftRate T y.2.1 p)) :
    let W := closedStrip (-r) r δ
    let J := fun y => (F y).2.1.1
    let J₁ := fun y => (G y ea).2.1.1
    let K := fun y => (F y).2.1.2
    (∀ y ∈ W,
      fderivWithin ℝ Φ W y ea = J y ∧
      fderivWithin ℝ F W y ea = G y ea ∧
      fderivWithin ℝ J W y ea = J₁ y ∧
      fderivWithin ℝ J W y et = (G y et).2.1.1 ∧
      ∀ j, fderivWithin ℝ Φ W y (unshift T y.2.1 (angle_in (Pi.single j 1))) = K y j) ∧
    ∀ z v, v ∈ Ioo (-r) r →
      fderivWithin ℝ J₁ W (0,z,v) ea = fderiv ℝ (slopeJ G) (z,v) (0,1) := by
  intro W J J₁ K
  constructor
  · intro y hy
    have normal := axis y hy ea
    rw [show shiftRate T y.2.1 ea = ea by simp [shiftRate,ea],row_normal] at normal
    have time := (axis y hy et).2
    rw [show shiftRate T y.2.1 et = et by simp [shiftRate,et]] at time
    have d := (sf.differentiableOn (by decide) _ hy).hasFDerivWithinAt
    have compose := (readSpacing.hasFDerivAt.comp_hasFDerivWithinAt _ d).fderivWithin
      (unique_closed _ _ _ _ hy)
    have same : fderivWithin ℝ J W y = readSpacing.comp (fderivWithin ℝ F W y) := compose
    refine ⟨normal.1,normal.2,?_,?_,?_⟩
    · rw [same,ContinuousLinearMap.comp_apply,normal.2]
      rfl
    · rw [same,ContinuousLinearMap.comp_apply,time]
      rfl
    · intro j
      rw [(axis y hy _).1,shift_cancel,row_side]
  intro z v hv
  have hy : ((0,z,v) : X) ∈ W := ⟨⟨neg_lt_zero.mpr hδ,le_rfl⟩,hv⟩
  have d := (sg.differentiableOn (by decide) _ hy).hasFDerivWithinAt
  have same : fderivWithin ℝ J₁ W (0,z,v) = verticalJ.comp (fderivWithin ℝ G W (0,z,v)) :=
    (verticalJ.hasFDerivAt.comp_hasFDerivWithinAt _ d).fderivWithin (unique_closed _ _ _ _ hy)
  rw [same,ContinuousLinearMap.comp_apply,slope_deriv hδ sg (x := (z,v)) hv]
  rfl

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end

#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.chart_partials
