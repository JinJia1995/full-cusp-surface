import MHDFourCusp.FieldRemoteBumps

/-!
# Even pressure data with two remote pairs of smaller bumps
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

variable {r θ x : ℝ}

def pair (r x : ℝ) :=
  copy (r*width) (centerAt r) x + copy (r*width) (-centerAt r) x

def change (r x : ℝ) :=
  slope (r*width) (centerAt r) x + slope (r*width) (-centerAt r) x

/-- The five bumps in (sw:remote-data), in symmetric pairs around the core. -/
def profile (θ x : ℝ) :=
  copy ell 0 x + θ*(pair 1 x + pair ratio x)

theorem pair_even (r x : ℝ) : pair r (-x) = pair r x := by
  simp only [pair,copy_even,neg_neg,add_comm]

theorem even (θ x : ℝ) : profile θ (-x) = profile θ x := by
  simp only [profile,pair_even,copy_even,neg_zero]

theorem pair_nonneg (hr : 0 < r) (x : ℝ) : 0 ≤ pair r x :=
  add_nonneg (copy_nonneg (mul_pos hr width_pos) _ _) (copy_nonneg (mul_pos hr width_pos) _ _)

theorem nonnegative (ht : 0 ≤ θ) (x : ℝ) : 0 ≤ profile θ x :=
  add_nonneg (copy_nonneg ell_pos _ _)
    (mul_nonneg ht (add_nonneg (pair_nonneg zero_lt_one _) (pair_nonneg ratio_pos _)))

theorem pair_smooth (r : ℝ) : ContDiff ℝ ∞ (pair r) :=
  (copy_smooth _ _).add (copy_smooth _ _)

theorem smooth (θ : ℝ) : ContDiff ℝ ∞ (profile θ) :=
  (copy_smooth _ _).add (contDiff_const.mul ((pair_smooth 1).add (pair_smooth ratio)))

theorem pair_deriv (hr : 0 < r) (x : ℝ) : HasDerivAt (pair r) (change r x) x :=
  (copy_deriv (mul_pos hr width_pos) _ x).add (copy_deriv (mul_pos hr width_pos) _ x)

theorem profile_deriv (θ x : ℝ) : deriv (profile θ) x =
    slope ell 0 x + θ*(change 1 x + change ratio x) :=
  ((copy_deriv ell_pos 0 x).add (((pair_deriv zero_lt_one x).add
    (pair_deriv ratio_pos x)).const_mul θ)).deriv

theorem odd (θ x : ℝ) : deriv (profile θ) (-x) = -deriv (profile θ) x := by
  have e := deriv_comp_neg (profile θ) x
  rw [show (fun y => profile θ (-y)) = profile θ from funext (even θ)] at e
  linarith only [e]

theorem change_right (hr : 0 < r) (hx : 0 ≤ x) :
    change r x = slope (r*width) (centerAt r) x := by
  have h : r*width ≤ |x - -centerAt r| := by
    refine le_trans ?_ (le_abs_self _)
    unfold width centerAt offset
    linarith only [hr,point_range.1,hx]
  rw [change,(copy_zero (mul_pos hr width_pos) h).2,add_zero]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.pair_even
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.even
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.pair_nonneg
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.nonnegative
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.pair_smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.pair_deriv
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.profile_deriv
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.odd
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.change_right
