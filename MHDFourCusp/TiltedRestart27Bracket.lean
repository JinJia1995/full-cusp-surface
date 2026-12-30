import MHDFourCusp.TiltedMovingPole
import MHDFourCusp.TiltedContactMotion

/-!
# A fixed physical cylinder around a supporting ray

The lower cubic displacement is taken from the supporting label, not
the instantaneous minimizing label. This avoids estimating a moving
center when constructing inverse images a definite time before impact.
-/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 6800
noncomputable section
namespace MHDFourCusp.Tube.Slice
open Cusp Set SimpleWave FromGraph
variable {r c C h u x z : ℝ} {J X : ℝ → ℝ}

theorem at_support (g : Slice J r c C h u) (dx : ∀ a ∈ Labels r, HasDerivAt X (J a) a)
    (hx : x ∈ Labels r) :
    c/3*|x-u|^3 + c*h*|x-u| ≤ |X x-X u| ∧
    |X x-X u| ≤ C/3*|x-u|^3 + C*h*|x-u| := by
  refine cubic_distance g.reference ?_ x hx g.lo.le (mul_nonneg g.lo.le g.time)
  intro a ha
  obtain ⟨below,above⟩ := g.bounds a ha
  exact ⟨J a,dx a ha,by linarith only [below],by linarith only [above]⟩

theorem root_support (g : Slice J r c C h u) (ht : 0 < h)
    (dx : ∀ a ∈ Labels r, HasDerivAt X (J a) a) (near : |z-X u| < c/3*(r/2)^3) :
    ∃ a ∈ Labels r, X a = z ∧ c*h ≤ J a ∧ c/3*|a-u|^3 ≤ |z-X u| := by
  have hr := g.radius
  have span : -r ≤ r := by linarith
  have pos (a) (ha : a ∈ Labels r) : c*h ≤ J a :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (a-u))) g.lo.le).trans
      (g.bounds a ha).1
  have mono := (branch_strict dx (fun a ha => (mul_pos g.lo ht).trans_le (pos a ha))).monotoneOn
  have low (a) (ha : a ∈ Labels r) : c/3*|a-u|^3 ≤ |X a-X u| :=
    (le_add_of_nonneg_right (mul_nonneg (mul_pos g.lo ht).le (abs_nonneg _))).trans
      (g.at_support dx ha).1
  have edge (a) (ha : a ∈ Labels r) (hg : r/2 ≤ |a-u|) : c/3*(r/2)^3 ≤ |X a-X u| :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (half_pos hr).le hg 3)
      (div_pos g.lo (by norm_num)).le).trans (low a ha)
  have hl := left_mem_Icc.mpr span
  have hh := right_mem_Icc.mpr span
  obtain ⟨h₁,h₂⟩ := abs_le.mp g.inside
  have zl := edge (-r) hl (by linarith only [neg_le_abs (-r-u),h₁,hr])
  have zh := edge r hh (by linarith only [le_abs_self (r-u),h₂,hr])
  rw [abs_of_nonpos (sub_nonpos.mpr (mono hl g.reference g.reference.1))] at zl
  rw [abs_of_nonneg (sub_nonneg.mpr (mono g.reference hh g.reference.2))] at zh
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc span (show ContinuousOn X (Labels r) from
    fun t ht => (dx t ht).continuousAt.continuousWithinAt)
    (show z ∈ Icc (X (-r)) (X r) from
      ⟨by linarith only [zl,(abs_lt.mp near).1],by linarith only [zh,(abs_lt.mp near).2]⟩)
  exact ⟨a,ha,e,pos a ha,(low a ha).trans_eq (by rw [e])⟩

end MHDFourCusp.Tube.Slice

namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open PressureRows (Chart label)
open FullCover (Angles)
open Collar (fixedEigen)
open History (speed)
open scoped ContDiff

def coreWidth (i : Family) (k Δ : ℝ) := columnWidth (tubeLow i k) Δ

theorem coreWidth_pos (i : Family) {k Δ : ℝ} (hk : 0 < k) (hd : 0 < Δ) :
    0 < coreWidth i k Δ := columnWidth_pos (tubeLow_pos i hk) hd

theorem coreWidth_le (i : Family) {k Δ : ℝ} (hk : 0 < k) (hd : 0 < Δ) :
    coreWidth i k Δ ≤ columnWidth k Δ := by
  have le : tubeLow i k ≤ k := (min_le_right _ _).trans (half_le_self hk.le)
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right le (by norm_num)) (by positivity)

theorem coreWidth_scale {i : Family} {k r ε Δ : ℝ} (hk : 0 < k) (hd : 0 < Δ)
    (width : Δ*ε^2 ≤ r) :
    2 * coreWidth i k Δ * ε^6 ≤ tubeLow i k / 3 * (r/2)^3 := by
  have pos := tubeLow_pos i hk
  have eq : 2 * coreWidth i k Δ * ε^6 = tubeLow i k / 3 * (Δ*ε^2/2)^3 := by
    unfold coreWidth columnWidth
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right width (by norm_num)) 3) (by positivity)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.Tube.Slice.root_support
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.coreWidth_scale
