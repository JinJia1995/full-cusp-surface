import MHDFourCusp.TiltedRestart27WordLimit
import MHDFourCusp.EntranceSlice

/-!
# Evaluating the physical derivative at moving longitudinal coordinates

The test line stays on one fixed physical time and one transverse
angle. A full second derivative bound on the regular part controls
the change of the Cartesian gradient. Its constant may depend on the
strictly positive gap to contact.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology
open FullAtlas (event)
open FullCover (Angles)
open PressureWord (Point jet)
open PressureRows (db)
open scoped ContDiff

theorem column_derivative_move {H w t x : ℝ} {Y X : ℕ → ℝ} {z : Angles}
    {f : ℕ → Point → State} {D : Point →L[ℝ] State} (hH : 0 ≤ H)
    (moving : Tendsto Y along (𝓝 x))
    (fixed : Tendsto (fun i => fderiv ℝ (f i) (event t x z)) along (𝓝 D))
    (paid : ∀ᶠ i in along, |Y i-X i| < w ∧ |x-X i| < w ∧
      ∀ y, |y-X i| < w → let p := event t y z
        ContDiffAt ℝ ∞ (f i) p ∧ ∀ α : PressureWord.Word, α.length = 2 → ‖jet α (f i) p‖ ≤ H) :
    Tendsto (fun i => fderiv ℝ (f i) (event t (Y i) z)) along (𝓝 D) := by
  let g := fun i y => fderiv ℝ (f i) (event t y z)
  have estimate : ∀ᶠ i in along, ‖g i (Y i)-g i x‖ ≤ 16*H*‖db‖ * ‖Y i-x‖ := by
    filter_upwards [paid] with i hi
    let A := Metric.ball (X i) w
    have good (y) (hy : y ∈ A) := hi.2.2 y (by simpa only [A,Metric.mem_ball,Real.dist_eq] using hy)
    have der (y) (hy : y ∈ A) : HasDerivAt (g i)
        (fderiv ℝ (fderiv ℝ (f i)) (event t y z) db) y :=
      (((good y hy).1.fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)).hasFDerivAt.comp_hasDerivAt y (Terminal.event_label t y z)
    refine (convex_ball (X i) w : Convex ℝ A).norm_image_sub_le_of_norm_deriv_le
      (f := g i) (fun y hy => (der y hy).differentiableAt) ?_ ?_ ?_
    · intro y hy
      rw [(der y hy).deriv]
      exact (ContinuousLinearMap.le_opNorm _ db).trans (mul_le_mul_of_nonneg_right
        (two_bound hH (good y hy).1 (good y hy).2) (norm_nonneg _))
    · simpa only [A,Metric.mem_ball,Real.dist_eq] using hi.2.1
    · simpa only [A,Metric.mem_ball,Real.dist_eq] using hi.1
  have small : Tendsto (fun i => 16*H*‖db‖ * ‖Y i-x‖) along (𝓝 0) := by
    simpa only [sub_self,norm_zero,mul_zero] using ((moving.sub_const x).norm.const_mul (16*H*‖db‖))
  have negligible : Tendsto (fun i => g i (Y i)-g i x) along (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) estimate small)
  have base : Tendsto (fun i => g i x) along (𝓝 D) := fixed
  simpa only [sub_add_cancel,zero_add] using negligible.add base

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.column_derivative_move
