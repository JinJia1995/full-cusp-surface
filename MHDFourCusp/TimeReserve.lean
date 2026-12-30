import MHDFourCusp.PlaneDynamics

/-!
# The gap to each terminal time below a lowered graph

Move the whole graph down by h. A point under this graph can be
advanced by h/2 along any longitudinal family. To prove this, take
the interval of possible new positions and solve for the original
label by the intermediate value theorem. This avoids extending the
forward flow or the solution across the upper graph.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.RegularCost
open MHD PlaneRays PlaneFlow Regional Set Filter Topology
open scoped ContDiff

variable {T : ℝ → ℝ} {U : PlaneRays.Profile} {K : Set State} {z : Point}
  {ε η D r h : ℝ} {τ a x C : Family → ℝ}

def lowered (T : ℝ → ℝ) (h : ℝ) := fun x => T x - h

theorem advance (bg : Background T U 1 K) (hh : 0 ≤ h) (hz : Below (lowered T h) z)
    (i : Family) : ∃ y, Below T (z.1+h/2,y) ∧ α U i (z.1+h/2,y) = α U i z := by
  let s := z.1+h/2
  let I := Icc (z.2-h) (z.2+h)
  have hi : z.2-h ≤ z.2+h := by linarith
  have he : z.1 < T z.2 - h := hz.2
  have h₀ : Below T z := ⟨hz.1,by linarith⟩
  have hm (y : ℝ) (hy : y ∈ I) : Below T (s,y) := by
    have hd : |z.2-y| ≤ h := abs_le.mpr ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    refine ⟨add_nonneg hz.1 (div_nonneg hh zero_le_two),?_⟩
    change z.1+h/2 < T y
    linarith only [he,bg.slope z.2 y,hd]
  let V := bg.velocity i
  have ht : z.1 ∈ Icc 0 s := ⟨hz.1,le_add_of_nonneg_right (div_nonneg hh zero_le_two)⟩
  have hv (y) (hy : y ∈ I) : |ray (speed U i) (s,y) z.1 - y| ≤ h := by
    have hc := (V.cone (hm y hy) ht).2
    change |ray (speed U i) (s,y) z.1 - y| ≤ 2*(z.1+h/2-z.1) at hc
    linarith only [hc]
  have hl : α U i (s,z.2-h) ≤ α U i z := by
    have hy := left_mem_Icc.mpr hi
    refine le_of_not_gt fun hn => ?_
    have hx := ((V.travel h₀).ordered (V.on_ray (hm _ hy) ht).2 hz.1).mpr hn
    exact (not_lt_of_ge (by linarith only [(abs_le.mp (hv _ hy)).2] :
      ray (speed U i) (s,z.2-h) z.1 ≤ z.2)) hx
  have hr : α U i z ≤ α U i (s,z.2+h) := by
    have hy := right_mem_Icc.mpr hi
    refine le_of_not_gt fun hn => ?_
    have hx' := ((V.on_ray (hm _ hy) ht).2.ordered (V.travel h₀) hz.1).mpr hn
    exact (not_lt_of_ge (by linarith only [(abs_le.mp (hv _ hy)).1] :
      z.2 ≤ ray (speed U i) (s,z.2+h) z.1)) hx'
  have hc : ContinuousOn (fun y => α U i (s,y)) I := fun y hy =>
    ((bg.inverse i (hm y hy)).1.continuousAt.comp
      (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
  obtain ⟨y,hy,he⟩ := intermediate_value_Icc hi hc (show α U i z ∈ Icc _ _ from ⟨hl,hr⟩)
  exact ⟨y,hm y hy,he⟩

theorem time_reserve (g : Ready ε η D r C T U τ a x) (hh : 0 ≤ h)
    (hz : Below (lowered T h) z) {i : Family} (hi : |α U i z| ≤ 18) :
    z.1+h/2 < τ i := by
  obtain ⟨y,hy,he⟩ := advance g.formation.background hh hz i
  exact g.tops.before _ hy i (by rw [he]; exact hi)

end MHDFourCusp.RegularCost
end
