import MHDFourCusp.TiltedChartCubic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# What the paid first derivatives give on an actual cut

The slope and state here are in physical units, before applying any
eigenvector rescaling. A single time derivative of the pulled position
gives a displacement of order ε⁵⁰ on the outer labels.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureWord (Point jet state Smooth)
open PressureWord.Top.Joint.Fiber (atLabel)
open scoped ContDiff

variable {q q₀ : Chart} {ε κ ρ s t₀ Y : ℝ} {z x : Point}

/-- Projections of the *same* unscaled packed difference pay for the
old-cut trace radius and for the two strict pressure margins. -/
theorem core_room (fee : ε^5 ≤ min (κ/4) (ρ/2))
    (start : dist (q₀.args z) (rest,0) ≤ min (κ/4) (ρ/2))
    (drift : ‖state q x - state q₀ z‖ ≤ ε^5) :
    dist (q.U x) rest ≤ ρ ∧ dist (q.U x) rest ≤ κ/2 ∧
      ‖fun j => q.K j x‖ ≤ κ/2 := by
  let w := state q x - state q₀ z
  have h : dist (q.args x) (q₀.args z) ≤ ε^5 := by
    rw [dist_eq_norm]
    exact max_le ((norm_fst_le w).trans drift)
      ((norm_snd_le w.2.1).trans ((norm_fst_le w.2).trans ((norm_snd_le w).trans drift)))
  have near := (dist_triangle _ _ _).trans (add_le_add (h.trans fee) start)
  rw [Chart.args,Prod.dist_eq,dist_zero_right] at near
  obtain ⟨state',tilt⟩ := max_le_iff.mp near
  exact ⟨by linarith only [state',min_le_right (κ/4) (ρ/2)],
    by linarith only [state',min_le_left (κ/4) (ρ/2)],
    by linarith only [tilt,min_le_left (κ/4) (ρ/2)]⟩

/-- The bound is along the exact clock of the energy. No physical-time
extension, and no absolute-position bound, is used. -/
theorem endpoint_displacement {F : Point → Point} {y : Strip.Point 2}
    (hs : s ∈ Icc 0 (2*ε^50)) (hY : 0 ≤ Y) (hF : ContDiff ℝ ∞ F)
    (reg : ∀ t ∈ Icc 0 s, Smooth q (F (atLabel t y)))
    (cost : ∀ t ∈ Icc 0 s, ‖jet [none] (q.Φ ∘ F) (atLabel t y)‖ ≤ Y)
    (start : q.Φ (F (atLabel 0 y)) = q₀.Φ (atLabel t₀ y)) :
    |q.Φ (F (atLabel s y))-q₀.Φ (atLabel t₀ y)| ≤ 2*Y*ε^50 := by
  let φ := fun t => q.Φ (F (atLabel t y))
  have der (t : ℝ) (ht : t ∈ Icc 0 s) :
      HasDerivAt φ (jet [none] (q.Φ ∘ F) (atLabel t y)) t := by
    have h : HasDerivAt (fun v => atLabel v y) Divergence.dt t := by
      simpa only [one_smul] using
        ((hasDerivAt_id' t).smul_const Divergence.dt).add_const (Cartesian.spatial 2 y)
    have d := (((reg t ht).graph.comp _ hF.contDiffAt).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t h
    exact d
  have b := (convex_Icc (𝕜 := ℝ) 0 s).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (der t ht).differentiableAt)
    (fun t ht => by rw [(der t ht).deriv]; exact cost t ht)
    (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
  rw [Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg hs.1] at b
  rw [← start]
  exact b.trans ((mul_le_mul_of_nonneg_left hs.2 hY).trans_eq (by ring))

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.core_room
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.endpoint_displacement
