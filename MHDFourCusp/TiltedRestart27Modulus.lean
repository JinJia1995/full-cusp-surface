import MHDFourCusp.TiltedRestart27Bracket

/-!
# Two-label and two-time estimates independent of the spacing floor

Subtracting the cubic at the fixed supporting label leaves a monotone
function. Its increments pay for an arbitrary pair of inverse labels;
neither label needs to be the minimizing label on its time slice.
The cube of the state increment is bounded by a physical distance.
-/
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7100
noncomputable section
namespace MHDFourCusp.Tube.Slice
open Cusp Set
variable {r c C h u x y : ℝ} {J X : ℝ → ℝ}

theorem inverse_distance (g : Slice J r c C h u) (dx : ∀ a ∈ Labels r, HasDerivAt X (J a) a)
    (hx : x ∈ Labels r) (hy : y ∈ Labels r) :
    c/12 * |x-y|^3 ≤ |X x-X y| := by
  let F := fun t => X t - c/3 * (t-u)^3
  have deriv (t) (ht : t ∈ Labels r) : HasDerivAt F (J t-c*(t-u)^2) t := by
    convert (dx t ht).sub ((((hasDerivAt_id' t).sub_const u).pow 3).const_mul (c/3)) using 1
    ring
  have mono : MonotoneOn F (Labels r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have hmem := interior_subset ht
    rw [(deriv t hmem).deriv]
    linarith only [(g.bounds t hmem).1,mul_nonneg g.lo.le g.time]
  have ordered (a b) (ha : a ∈ Labels r) (hb : b ∈ Labels r) (hab : a ≤ b) :
      c/12*|b-a|^3 ≤ |X b-X a| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    apply le_trans _ (le_abs_self _)
    have loss := mul_nonneg (mul_nonneg g.lo.le (sub_nonneg.mpr hab)) (sq_nonneg (a+b-2*u))
    have diff := mono ha hb hab
    unfold F at diff
    linarith only [diff,loss]
  rcases le_total y x with le|le
  · exact ordered y x hy hx le
  rw [abs_sub_comm x,abs_sub_comm (X x)]
  exact ordered x y hx hy le

end MHDFourCusp.Tube.Slice

namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Set

def modulusCost (c B D : ℝ) := B^3 * 4 * (4 + 12/c * max 1 D)

theorem modulusCost_pos {c B : ℝ} (hc : 0 < c) (hB : 0 < B) (D : ℝ) :
    0 < modulusCost c B D := by
  unfold modulusCost
  have h : 0 < max 1 D := zero_lt_one.trans_le (le_max_left _ _)
  positivity

theorem cube_modulus {c B D X Y Z s t a b R : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B) (hs : s ∈ Icc (0:ℝ) 2) (ht : t ∈ Icc (0:ℝ) 2)
    (hr : 0 ≤ R) (bound : R ≤ B*(|s-t|+|a-b|))
    (inverse : c/12 * |a-b|^3 ≤ |X-Z|) (motion : |Y-Z| ≤ D*|s-t|) :
    R^3 ≤ modulusCost c B D * (|s-t|+|X-Y|) := by
  let u := |s-t|
  let v := |a-b|
  let A := max 1 D
  have hu : 0 ≤ u := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have lu : u ≤ 2 :=
    abs_le.mpr ⟨by linarith only [hs.1,ht.2],by linarith only [hs.2,ht.1]⟩
  have price : u^3 ≤ 4*(u+|X-Y|) := by
    have p := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu lu 2) hu
    linarith only [p,abs_nonneg (X-Y)]
  have cost : c/12*v^3 ≤ A*(u+|X-Y|) := by
    rw [mul_add]
    refine (inverse.trans (abs_sub_le _ Y _)).trans ?_
    rw [add_comm]
    exact add_le_add (motion.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hu))
      (le_mul_of_one_le_left (abs_nonneg _) (le_max_left _ _))
  have label : v^3 ≤ 12/c*A*(u+|X-Y|) := by
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left cost (by positivity : 0 ≤ 12/c))
    rw [← mul_assoc,show 12/c*(c/12)=1 by field_simp,one_mul]
  have add : (u+v)^3 ≤ 4*(u^3+v^3) := by
    linarith only [mul_nonneg (add_nonneg hu hv) (sq_nonneg (u-v))]
  refine (pow_le_pow_left₀ hr bound 3).trans ?_
  rw [mul_pow,modulusCost,mul_assoc (B^3*4),mul_assoc (B^3)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [add_mul]
  exact add_le_add price label

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.Tube.Slice.inverse_distance
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.cube_modulus
