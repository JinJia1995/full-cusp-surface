import MHDFourCusp.FieldRemoteData

/-!
# The three disjoint ranges of absolute positions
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

variable {x y r : ℝ}

def Outer (x : ℝ) : Prop := 494/1000 ≤ |x| ∧ |x| ≤ 506/1000
def Inner (x : ℝ) : Prop := 149/1000 ≤ |x| ∧ |x| ≤ 157/1000

theorem pair_zero (hr : 0 < r) (hx : r*width ≤ |(|x| - centerAt r)|) :
    pair r x = 0 ∧ change r x = 0 := by
  have hc : 0 < centerAt r := add_pos point_range.1 (mul_pos hr (by norm_num [offset]))
  have e : r*width ≤ |x-centerAt r| :=
    hx.trans (by simpa only [abs_of_pos hc] using abs_abs_sub_abs_le_abs_sub x (centerAt r))
  have f : r*width ≤ |x- -centerAt r| :=
    hx.trans (by simpa only [abs_neg,abs_of_pos hc] using abs_abs_sub_abs_le_abs_sub x (-centerAt r))
  obtain ⟨h₁,h₂⟩ := copy_zero (mul_pos hr width_pos) e
  obtain ⟨h₃,h₄⟩ := copy_zero (mul_pos hr width_pos) f
  simp only [pair,change,h₁,h₂,h₃,h₄,add_zero,and_self]

theorem outer_zero (hx : ¬Outer x) : pair 1 x = 0 ∧ change 1 x = 0 := by
  apply pair_zero zero_lt_one
  by_contra! lt
  rw [abs_lt] at lt
  unfold width centerAt offset at lt
  exact hx (by constructor <;> linarith only [point_range.1,point_range.2,lt])

theorem inner_zero (hx : ¬Inner x) : pair ratio x = 0 ∧ change ratio x = 0 := by
  apply pair_zero ratio_pos
  by_contra! lt
  rw [abs_lt] at lt
  unfold width centerAt offset at lt
  exact hx (by constructor <;>
    linarith only [point_range.1,point_range.2,ratio_range.1,ratio_range.2,lt])

theorem away (θ : ℝ) (ho : ¬Outer x) (hi : ¬Inner x) :
    profile θ x = copy ell 0 x ∧ deriv (profile θ) x = slope ell 0 x := by
  rw [profile_deriv,profile]
  simp only [(outer_zero ho).1,(outer_zero ho).2,(inner_zero hi).1,(inner_zero hi).2,
    add_zero,mul_zero,and_self]

theorem core (θ : ℝ) (hx : |x| ≤ 1/1000) :
    profile θ x = copy ell 0 x ∧ deriv (profile θ) x = slope ell 0 x :=
  away θ (fun e => by linarith only [hx,e.1]) (fun e => by linarith only [hx,e.1])

theorem core_zero (hx : 1/1000 ≤ |x|) : copy ell 0 x = 0 ∧ slope ell 0 x = 0 := by
  apply copy_zero ell_pos
  rw [sub_zero,ell]
  linarith only [hx]

theorem far_zero (θ : ℝ) (hx : 1/1000 ≤ |x|) (ho : ¬Outer x) (hi : ¬Inner x) :
    profile θ x = 0 ∧ deriv (profile θ) x = 0 :=
  ⟨(away θ ho hi).1.trans (core_zero hx).1,(away θ ho hi).2.trans (core_zero hx).2⟩

theorem outside (θ : ℝ) (hx : 51/100 ≤ |x|) : profile θ x = 0 :=
  (far_zero θ (by linarith only [hx]) (fun e => by linarith only [hx,e.2])
    (fun e => by linarith only [hx,e.2])).1

theorem compact (θ : ℝ) : HasCompactSupport (profile θ) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := (-51/100:ℝ)) (b := 51/100)) ?_
  intro x h
  have hx : |x| < 51/100 := lt_of_not_ge (fun e => h (outside θ e))
  simpa only [mem_Icc,neg_div] using (abs_le.mp hx.le)

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.pair_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.outer_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.inner_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.away
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.core
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.core_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.far_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.outside
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.compact
