import MHDFourCusp.FieldRemoteBands

/-!
# Inactive remote contributions and the unchanged core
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

variable {x θ : ℝ}

theorem outer_deriv (θ : ℝ) (hx : 0 ≤ x) (h : Outer x) :
    deriv (profile θ) x = θ*slope width (centerAt 1) x := by
  have a := (core_zero (x := x) (by linarith only [h.1])).2
  have d := (inner_zero (x := x) (fun e => by linarith only [h.1,e.2])).2
  rw [profile_deriv,a,d,zero_add,add_zero,change_right zero_lt_one hx,one_mul]

theorem inner_deriv (θ : ℝ) (hx : 0 ≤ x) (h : Inner x) :
    deriv (profile θ) x = θ*slope (ratio*width) (centerAt ratio) x := by
  have a := (core_zero (x := x) (by linarith only [h.1])).2
  have d := (outer_zero (x := x) (fun e => by linarith only [h.2,e.1])).2
  rw [profile_deriv,a,d,zero_add,zero_add,change_right ratio_pos hx]

private theorem one_slope (h : θ ∈ Icc (0:ℝ) (1/2)) (a c x : ℝ) :
    |θ*slope a c x| ≤ Bump.m/2 := by
  rw [abs_mul,abs_of_nonneg h.1]
  have e : |slope a c x| ≤ Bump.m := abs_le.mpr ⟨lower _,upper _⟩
  linarith only [mul_le_mul h.2 e (abs_nonneg _) (by norm_num)]

private theorem small_right (h : θ ∈ Icc (0:ℝ) (1/2)) (hx : 0 ≤ x) (g : 1/1000 ≤ |x|) :
    |deriv (profile θ) x| ≤ Bump.m/2 := by
  by_cases ho : Outer x
  · rw [outer_deriv θ hx ho]; exact one_slope h _ _ _
  by_cases hi : Inner x
  · rw [inner_deriv θ hx hi]; exact one_slope h _ _ _
  rw [(far_zero θ g ho hi).2,abs_zero]
  exact half_pos Bump.m_pos |>.le

theorem small_away (h : θ ∈ Icc (0:ℝ) (1/2)) (g : 1/1000 ≤ |x|) :
    |deriv (profile θ) x| ≤ Bump.m/2 := by
  rcases le_total 0 x with l|r
  · exact small_right h l g
  · have e := small_right h (neg_nonneg.mpr r) (by rwa [abs_neg])
    rwa [odd,abs_neg] at e

theorem point_near : |point| < 1/1000 := by
  rw [abs_of_pos point_range.1]
  linarith only [point_range.2]

theorem values (θ : ℝ) :
    profile θ point = ell * ψ q ∧ deriv (profile θ) point = -Bump.m := by
  obtain ⟨a,b⟩ := core θ point_near.le
  rw [copy,sub_zero,point,mul_div_cancel_left₀ _ ell_pos.ne'] at a
  rw [slope,sub_zero,point,mul_div_cancel_left₀ _ ell_pos.ne',Bump.deriv_q] at b
  exact ⟨a,b⟩

theorem amplitude (θ : ℝ) : strength (profile θ) point = Bump.m := by
  rw [strength,(values θ).2,neg_neg]

theorem strict (h : θ ∈ Icc (0:ℝ) (1/2)) (x : ℝ) (hx : x ≠ point) :
    deriv (profile θ) point < deriv (profile θ) x := by
  rw [(values θ).2]
  rcases le_total |x| (1/1000) with l|r
  · rw [(core θ l).2,slope,sub_zero]
    apply Bump.deriv_min
    exact fun e => hx (by rw [(div_eq_iff ell_pos.ne').mp e,mul_comm,point])
  · linarith only [Bump.m_pos,(abs_le.mp (small_away h r)).1]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.outer_deriv
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.inner_deriv
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.small_away
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.point_near
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.values
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.amplitude
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.strict
