import MHDFourCusp.GeneralBackground
import MHDFourCusp.GraphDomain

/-!
# Space inversion preserves the MHD equations when velocity changes sign
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Parity
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullAtlas (event)
open FullCover (Angles)
open Divergence (Point Field dt dx spatial)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1100

/-- Polar velocity reverses. Pressure, axial magnetic field and entropy stay fixed. -/
def reverseState : State →L[ℝ] State :=
  ofRows fun k => match k with
    | .inr (.inl i) => -coord (v i)
    | l => coord l

@[simp] theorem press (U : State) : reverseState U p = U p := rfl
@[simp] theorem vel (U : State) (j : Fin 3) : reverseState U (v j) = -U (v j) := rfl
@[simp] theorem magnetic (U : State) (j : Fin 3) : reverseState U (mag j) = U (mag j) := rfl
@[simp] theorem entropy (U : State) : reverseState U S = U S := rfl
@[simp] theorem density (U : State) : rho (reverseState U) = rho U := rfl

theorem fixed {U : State} (h : ∀ j, U (v j) = 0) : reverseState U = U := by
  apply PiLp.ext
  rintro (_ | j | j | _)
  · rfl
  · exact show reverseState U (v j) = U (v j) by rw [vel,h,neg_zero]
  · rfl
  · rfl

theorem norm_reverse (U : State) : ‖reverseState U‖ = ‖U‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply congrArg Real.sqrt
  apply Finset.sum_congr rfl
  rintro (_ | j | j | _) _
  · rfl
  · change ‖reverseState U (v j)‖ ^ 2 = ‖U (v j)‖ ^ 2
    rw [vel, norm_neg]
  · rfl
  · rfl

theorem safe {U : State} {b r : ℝ} (h : U ∈ Metric.ball (background b) r) :
    reverseState U ∈ Metric.ball (background b) r := by
  rw [Metric.mem_ball,dist_eq_norm,← fixed (background_v b),← map_sub,norm_reverse]
  exact show ‖U-background b‖ < r by rwa [Metric.mem_ball,dist_eq_norm] at h

theorem equations (U V : State) (d : Fin 3 → State)
    (h : ∀ k, physical U V d k = 0) :
    ∀ k, physical (reverseState U) (reverseState V) (fun i => -reverseState (d i)) k = 0 := by
  rintro (_ | j | j | _)
  · simpa [physical,material,divV,PiLp.neg_apply] using h p
  · have e := h (v j)
    change rho _ * material _ _ _ (v j) + total _ _ - magneticDerivative _ _ (mag j) = _
    change rho _ * material _ _ _ (v j) + total _ _ - magneticDerivative _ _ (mag j) = _ at e
    simp only [density,material,vel,magnetic,PiLp.neg_apply,neg_neg,neg_mul,Finset.sum_neg_distrib,
      map_neg,total_apply,press,magneticDerivative,mul_neg] at e ⊢
    linarith only [e]
  · have e := h (mag j)
    change material _ _ _ (mag j) + reverseState U (mag j) * divV _ -
      magneticDerivative _ _ (v j) = _
    change material _ _ _ (mag j) + U (mag j) * divV _ - magneticDerivative _ _ (v j) = _ at e
    simpa only [material,divV,magneticDerivative,vel,magnetic,PiLp.neg_apply,neg_neg,neg_mul_neg]
      using e
  · have e := h S
    change material _ _ _ S = _
    change material _ _ _ S = _ at e
    simpa only [material,vel,entropy,PiLp.neg_apply,neg_mul_neg] using e

end MHDFourCusp.MHD.General.Parity
end
#print axioms MHDFourCusp.MHD.General.Parity.fixed
#print axioms MHDFourCusp.MHD.General.Parity.norm_reverse
#print axioms MHDFourCusp.MHD.General.Parity.safe
#print axioms MHDFourCusp.MHD.General.Parity.equations
