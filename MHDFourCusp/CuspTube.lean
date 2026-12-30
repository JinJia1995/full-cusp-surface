import CuspScale
import CubicDistance
import BranchInverse

/-!
# Moving the center of a quadratic spacing estimate

The reference curve need not minimize the spacing. Comparison of its
value with the minimum transfers both estimates to any minimizing
label. Neither a time derivative of the minimizer nor a bound for
its inverse is needed. All quantities in this file are scalar.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Tube
open Set Cusp.FromGraph Cusp.SimpleWave

def Labels (r : ℝ) := Icc (-r) r
def Minimizes (J : ℝ → ℝ) (r m : ℝ) := m ∈ Labels r ∧ ∀ a ∈ Labels r, J m ≤ J a
def lower (c : ℝ) := c/4
def upper (c C : ℝ) := C * (3+2*(C/c))

structure Slice (J : ℝ → ℝ) (r c C h u : ℝ) : Prop where
  radius : 0 < r
  lo : 0 < c
  hi : 0 < C
  time : 0 ≤ h
  inside : |u| ≤ r/4
  continuous : ContinuousOn J (Labels r)
  bounds : ∀ a ∈ Labels r, c*(h+(a-u)^2) ≤ J a ∧ J a ≤ C*(h+(a-u)^2)

variable {r c C h u m a z : ℝ} {J X : ℝ → ℝ}

theorem upper_pos (hc : 0 < c) (hC : 0 < C) : 0 < upper c C := by
  unfold upper
  positivity

theorem lower_pos (hc : 0 < c) : 0 < lower c := by
  unfold lower
  positivity

theorem distance (a b c : ℝ) : (a-b)^2 ≤ 2*(a-c)^2+2*(b-c)^2 := by
  linarith only [sq_nonneg (a+b-2*c)]

namespace Slice
variable (g : Slice J r c C h u)
include g

theorem reference : u ∈ Labels r :=
  abs_le.mp (g.inside.trans (by linarith [g.radius]))

theorem minimum : ∃ m, Minimizes J r m := by
  obtain ⟨a,ha,he⟩ := isCompact_Icc.exists_isMinOn ⟨_,g.reference⟩ g.continuous
  exact ⟨a,ha,fun _ hz => he hz⟩

theorem shift (hm : Minimizes J r m) : (m-u)^2 ≤ C/c*h := by
  have he := (g.bounds u g.reference).2
  rw [sub_self,zero_pow (by decide : 2 ≠ 0),add_zero] at he
  rw [div_mul_eq_mul_div,le_div_iff₀ g.lo,mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left g.time) g.lo.le).trans
    ((g.bounds m hm.1).1.trans ((hm.2 _ g.reference).trans he))

theorem middle (hm : Minimizes J r m) (hs : C/c*h ≤ (r/4)^2) : |m| ≤ r/2 := by
  have hx : |m-u| ≤ r/4 := by
    apply le_of_sq_le_sq _ (by linarith [g.radius])
    rw [sq_abs]
    exact (g.shift hm).trans hs
  linarith only [abs_sub_abs_le_abs_sub m u,hx,g.inside]

theorem moving (hm : Minimizes J r m) (ha : a ∈ Labels r) :
    lower c * (a-m)^2 + lower c*h ≤ J a ∧ J a ≤ upper c C * (a-m)^2 + upper c C*h := by
  have hc := g.lo
  have hC := g.hi
  have ht := g.time
  constructor
  · have hs := (g.bounds m hm.1).1.trans (hm.2 a ha)
    have h₁ := mul_le_mul_of_nonneg_left (distance a m u) hc.le
    unfold lower
    linarith only [h₁,hs,(g.bounds a ha).1,mul_nonneg hc.le ht]
  · refine (g.bounds a ha).2.trans ?_
    rw [← mul_add,upper,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    have hp : 0 ≤ C/c := (div_pos hC hc).le
    linarith only [distance a u m,show (u-m)^2 ≤ C/c*h by rw [sub_sq_comm]; exact g.shift hm,
      sq_nonneg (a-m),mul_nonneg hp (sq_nonneg (a-m)),ht]

theorem displacement (hm : Minimizes J r m)
    (hx : ∀ a ∈ Labels r, HasDerivAt X (J a) a) (ha : a ∈ Labels r) :
    lower c/3*|a-m|^3 + lower c*h*|a-m| ≤ |X a-X m| ∧
    |X a-X m| ≤ upper c C/3*|a-m|^3 + upper c C*h*|a-m| :=
  cubic_distance hm.1 (fun b hb => ⟨J b,hx b hb,g.moving hm hb⟩)
    a ha (lower_pos g.lo).le (mul_nonneg (lower_pos g.lo).le g.time)

end Slice

def radius (c r : ℝ) := lower c/3*(r/2)^3

theorem radius_pos (hc : 0 < c) (hr : 0 < r) : 0 < Tube.radius c r := by
  have := lower_pos hc
  unfold radius
  positivity

theorem Slice.root (g : Slice J r c C h u) (ht : 0 < h)
    (hm : Minimizes J r m) (hs : C/c*h ≤ (r/4)^2)
    (hx : ∀ a ∈ Labels r, HasDerivAt X (J a) a) (hz : |z-X m| < Tube.radius c r) :
    ∃ a, InnerRoot X (-r) r z a := by
  have hr := g.radius
  have span : -r ≤ r := by linarith
  have hj (a) (ha : a ∈ Labels r) :=
    (mul_pos g.lo (add_pos_of_pos_of_nonneg ht (sq_nonneg (a-u)))).trans_le (g.bounds a ha).1
  have edge (a) (ha : a ∈ Labels r) (hg : r/2 ≤ |a-m|) : Tube.radius c r ≤ |X a-X m| := by
    have hc := lower_pos g.lo
    refine le_trans ?_ (g.displacement hm hx ha).1
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hr).le hg 3) (by positivity))
      (by positivity)
  have le := (branch_strict hx hj).monotoneOn
  have hl := left_mem_Icc.mpr span
  have hh := right_mem_Icc.mpr span
  obtain ⟨h₁,h₂⟩ := abs_le.mp (g.middle hm hs)
  apply branch_root span hx hj
  · have he := edge (-r) hl (by linarith only [neg_le_abs (-r-m),h₁])
    rw [abs_of_nonpos (sub_nonpos.mpr (le hl hm.1 hm.1.1))] at he
    linarith only [he,(abs_lt.mp hz).1]
  · have he := edge r hh (by linarith only [le_abs_self (r-m),h₂])
    rw [abs_of_nonneg (sub_nonneg.mpr (le hm.1 hh hm.1.2))] at he
    linarith only [he,(abs_lt.mp hz).2]

/-- The dimensionless longitudinal derivative D may be the norm of
a vector divided by the Cauchy amplitude. -/
theorem physical_scale {L B : ℝ} (hc : 0 < c) (hC : 0 < C) (hL : 0 < L) (hB : 0 < B) :
    ∃ l H : ℝ, 0 < l ∧ 0 < H ∧ ∀ {r h u m a : ℝ} {J X : ℝ → ℝ},
      Slice J r c C h u → 0 < h → Minimizes J r m →
      (∀ a ∈ Labels r, HasDerivAt X (J a) a) → a ∈ Labels r →
      ∀ D : ℝ, 0 ≤ D → L ≤ J a * D → J a * D ≤ B →
      l ≤ (h+|X a-X m|^((2:ℝ)/3))*D ∧ (h+|X a-X m|^((2:ℝ)/3))*D ≤ H := by
  obtain ⟨l,H,hl,hH,he⟩ := cusp_scale (lower_pos hc) (upper_pos hc hC)
    (lower_pos hc) (upper_pos hc hC) hL hB
  refine ⟨l,H,hl,hH,?_⟩
  intro r h u m a J X g ht hm hx ha D hd hlo hhi
  obtain ⟨p,q⟩ := g.displacement hm hx ha
  obtain ⟨p',q'⟩ := g.moving hm ha
  rw [← sq_abs (a-m)] at p' q'
  exact he _ _ _ _ (abs_nonneg _) ht (abs_nonneg _) hd p q
    (hlo.trans (mul_le_mul_of_nonneg_right q' hd))
    ((mul_le_mul_of_nonneg_right p' hd).trans hhi)

end MHDFourCusp.Tube
end
