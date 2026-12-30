import MHDFourCusp.GeneralParityState
import MHDFourCusp.GeneralParityUniform

/-!
# Exchange of left and right branches under spatial inversion
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.EqualRates
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullAtlas (event)
open FullCover (Angles)
open Divergence (Point Field dt dx spatial)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1100
open Parity (reverseState)
variable {b : ℝ}

def exchange : Family → Family
  | .leftFast => .rightFast
  | .leftSlow => .rightSlow
  | .rightSlow => .leftSlow
  | .rightFast => .leftFast

theorem exchange_twice (i : Family) : exchange (exchange i) = i := by cases i <;> rfl

theorem exchange_sign (i : Family) : (exchange i).sign = -i.sign := by
  cases i <;> norm_num [exchange,Family.sign]

theorem exchange_branch (i : Family) : (exchange i).branch = i.branch := by cases i <;> rfl

theorem exchange_square (i : Family) (U : State) :
    sqSpeed (exchange i) U = sqSpeed i U := by
  rw [sqSpeed,sqSpeed,exchange_branch]

theorem exchange_speed (i : Family) (U : State) :
    relSpeed (exchange i) U = -relSpeed i U := by
  rw [relSpeed,relSpeed,exchange_sign,exchange_square,neg_mul]

theorem exchange_c (i : Family) (b : ℝ) : c b (exchange i) = -c b i := by
  rw [c_eq,c_eq,exchange_speed]

theorem exchange_genuine (i : Family) (hb : b ∈ fields) :
    genuine (exchange i) (background b) = -genuine i (background b) := by
  rw [pressure_genuine _ hb,pressure_genuine _ hb,w,w,exchange_c,neg_sq,neg_div,neg_mul]

theorem exchange_column (i : Family) (U : State) :
    reverseState (column i U) = column (exchange i) U := by
  apply PiLp.ext
  rintro (_ | j | j | _)
  · rfl
  · change -(column i U (v j)) = column (exchange i) U (v j)
    by_cases h : j = 0
    · rw [h,column_v0,column_v0,exchange_speed]
    rw [column_v _ _ h,column_v _ _ h,exchange_square,exchange_speed]
    ring
  · change column i U (mag j) = column (exchange i) U (mag j)
    by_cases h : j = 0
    · rw [h,column_mag0,column_mag0]
    rw [column_mag _ _ h,column_mag _ _ h,exchange_square]
  · rfl

theorem reverse_direction (b : ↥fields) :
    reverseState (direction even b) = direction even b := by
  rw [direction,PlaneBlock.synth_apply,map_sum]
  let e : Family ≃ Family := ⟨exchange,exchange,exchange_twice,exchange_twice⟩
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  change reverseState ((i.sign * (genuine i (background b))⁻¹) • column i (background b)) =
    ((exchange i).sign * (genuine (exchange i) (background b))⁻¹) • column (exchange i) (background b)
  rw [map_smul,exchange_column,exchange_sign,exchange_genuine _ b.property,inv_neg,neg_mul_neg]

theorem reverse_pulse (b : ↥fields) (x : ℝ) :
    reverseState (pulse even b (-x)) = pulse even b x := by
  rw [pulse,pulse,Bump.even,map_smul,reverse_direction]

end MHDFourCusp.MHD.General.EqualRates
end
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_twice
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_sign
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_branch
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_square
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_speed
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_c
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_genuine
#print axioms MHDFourCusp.MHD.General.EqualRates.exchange_column
#print axioms MHDFourCusp.MHD.General.EqualRates.reverse_direction
#print axioms MHDFourCusp.MHD.General.EqualRates.reverse_pulse
