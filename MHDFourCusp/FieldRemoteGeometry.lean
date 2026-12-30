import MHDFourCusp.FieldRemoteBands

/-!
# Positions reached by the second ray when the first meets a remote bump
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

namespace Remote
open Bump (ψ q)

variable {r u : ℝ}

def Allowed (r : ℝ) := 306/1000 ≤ |r| ∧ |r| ≤ 80/100

theorem ordinary_allowed (h : Ordinary r) : Allowed r :=
  ⟨by linarith only [h.1],h.2⟩

theorem ratio_allowed : Allowed ratio := by
  rw [Allowed,abs_of_pos ratio_pos]
  exact ⟨ratio_range.1.le,by linarith only [ratio_range.2]⟩

theorem bounds (hu : 0 ≤ u) (r : ℝ) :
    |r| * u-point ≤ |point+r*u| ∧ |point+r*u| ≤ point+|r| * u := by
  have hi := abs_add_le point (r*u)
  have lo := abs_sub_abs_le_abs_sub (r*u) (-point)
  rw [sub_neg_eq_add,add_comm,abs_neg,abs_of_pos point_range.1,
    abs_mul,abs_of_nonneg hu] at lo
  rw [abs_mul,abs_of_nonneg hu,abs_of_pos point_range.1] at hi
  exact ⟨lo,hi⟩

theorem stays_near (hu : 0 ≤ u) (hr : Allowed r) (h : |point+u| ≤ 1/1000) :
    |point+r*u| ≤ 1/1000 := by
  linarith only [(bounds hu r).2,mul_le_mul_of_nonneg_right hr.2 hu,
    point_range.1,point_range.2,le_abs_self (point+u),h]

theorem from_inner (hu : 0 ≤ u) (hr : Allowed r) (h : Inner (point+u)) :
    1/1000 ≤ |point+r*u| ∧ |point+r*u| < 149/1000 := by
  rw [Inner,abs_of_pos (add_pos_of_pos_of_nonneg point_range.1 hu)] at h
  have b := bounds hu r
  constructor <;> linarith only [h,point_range.1,point_range.2,b,
    mul_le_mul_of_nonneg_right hr.1 hu,mul_le_mul_of_nonneg_right hr.2 hu]

theorem from_outer (hu : 0 ≤ u) (hr : Ordinary r) (h : Outer (point+u)) :
    157/1000 < |point+r*u| ∧ |point+r*u| < 494/1000 := by
  rw [Outer,abs_of_pos (add_pos_of_pos_of_nonneg point_range.1 hu)] at h
  have b := bounds hu r
  constructor <;> linarith only [h,point_range.1,point_range.2,b,
    mul_le_mul_of_nonneg_right hr.1 hu,mul_le_mul_of_nonneg_right hr.2 hu]

theorem meets_inner (hu : 0 ≤ u) (h : Outer (point+u)) : Inner (point+ratio*u) := by
  rw [Outer,abs_of_pos (add_pos_of_pos_of_nonneg point_range.1 hu)] at h
  have b := bounds hu ratio
  rw [abs_of_pos ratio_pos] at b
  constructor <;> linarith only [h,point_range.1,point_range.2,b,
    mul_le_mul_of_nonneg_right ratio_range.1.le hu,
    mul_le_mul_of_nonneg_right ratio_range.2.le hu]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ordinary_allowed
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ratio_allowed
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.stays_near
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.from_inner
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.from_outer
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.meets_inner
