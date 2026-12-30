import MHDFourCusp.FieldRemoteGeometry
import MHDFourCusp.FieldRemoteCompression

/-!
# Only one pair of rays contributes a new product of slopes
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

def along (θ r u : ℝ) :=
  deriv (profile θ) (point+u) * deriv (profile θ) (point+r*u)

def initial (r u : ℝ) := slope ell 0 (point+u) * slope ell 0 (point+r*u)

def extra (u : ℝ) := deriv ψ ((u-offset)/width) ^ 2

theorem along_off (θ : ℝ) (hu : 0 ≤ u) (hr : Allowed r) (h : ¬Outer (point+u)) :
    along θ r u = initial r u := by
  rw [along,initial]
  rcases le_total |point+u| (1/1000) with near|far
  · rw [(core θ near).2,(core θ (stays_near hu hr near)).2]
  rw [(core_zero far).2,zero_mul]
  by_cases inner : Inner (point+u)
  · obtain ⟨a,b⟩ := from_inner hu hr inner
    rw [(far_zero θ a (fun e => by linarith only [b,e.1]) (fun e => not_le.mpr b e.1)).2,
      mul_zero]
  · rw [(far_zero θ far h inner).2,zero_mul]

theorem along_ordinary (θ : ℝ) (hu : 0 ≤ u) (hr : Ordinary r) :
    along θ r u = initial r u := by
  by_cases h : Outer (point+u)
  · obtain ⟨lo,hi⟩ := from_outer hu hr h
    have a := (core_zero (x := point+u) (by linarith only [h.1])).2
    have b := (far_zero θ (x := point+r*u) (by linarith only [lo])
      (fun e => not_le.mpr hi e.1) (fun e => not_le.mpr lo e.2)).2
    rw [along,initial,a,b,mul_zero,zero_mul]
  · exact along_off θ hu (ordinary_allowed hr) h

theorem extra_zero (h : ¬Outer (point+u)) : extra u = 0 := by
  have e : width ≤ |u-offset| := by
    by_contra! lt
    rw [abs_lt,width,offset] at lt
    have g : 0 < point+u := by linarith only [lt,point_range.1]
    apply h
    rw [Outer,abs_of_pos g]
    constructor <;> linarith only [lt,point_range.1,point_range.2]
  change slope width offset u ^ 2 = 0
  rw [(copy_zero width_pos e).2,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem coincident (θ : ℝ) (hu : 0 ≤ u) (h : Outer (point+u)) :
    along θ ratio u = θ^2 * extra u := by
  have g : 0 ≤ point+u := add_nonneg point_range.1.le hu
  have j : 0 ≤ point+ratio*u := add_nonneg point_range.1.le (mul_nonneg ratio_pos.le hu)
  have e : (point+ratio*u-centerAt ratio)/(ratio*width) = (u-offset)/width := by
    rw [centerAt,show point+ratio*u-(point+ratio*offset) = ratio*(u-offset) by ring]
    exact mul_div_mul_left _ _ ratio_pos.ne'
  rw [along,outer_deriv θ g h,inner_deriv θ j (meets_inner hu h),slope,slope,
    e,show point+u-centerAt 1 = u-offset by unfold centerAt; ring,extra]
  ring

theorem along_ratio (θ : ℝ) (hu : 0 ≤ u) :
    along θ ratio u = initial ratio u + θ^2 * extra u := by
  by_cases h : Outer (point+u)
  · have a := (core_zero (x := point+u) (by linarith only [h.1])).2
    rw [coincident θ hu h,initial,a,zero_mul,zero_add]
  rw [along_off θ hu ratio_allowed h,extra_zero h,mul_zero,add_zero]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.along_off
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.along_ordinary
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.extra_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.coincident
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.along_ratio
