import JetLimit

/-!
# Identification of the derivative on a convex time slab

At the initial slice we have uniform convergence of the derivatives
only on the future side. For x and y in the slab the entire segment
joining them stays there. Subtracting the linear map J x in the mean
value estimate gives a remainder estimate that passes to the limit
using pointwise convergence at just these two endpoints.
-/

namespace Cusp.Cartesian
open Set Filter
open scoped ContDiff Topology

theorem closed_derivative {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set D} {W : ℕ → D → E} {U : D → E} {J : D → D →L[ℝ] E}
    (convex : Convex ℝ S)
    (smooth : ∀ᶠ i in atTop, ∀ x ∈ S, ContDiffAt ℝ ∞ (W i) x)
    (value : ∀ x ∈ S, Tendsto (fun i => W i x) atTop (𝓝 (U x)))
    (jets : TendstoUniformlyOn (fun i => fderiv ℝ (W i)) J atTop S) :
    ContinuousOn J S ∧ ∀ x ∈ S, HasFDerivWithinAt U (J x) S x := by
  have cont : ContinuousOn J S := by
    apply jets.continuousOn
    filter_upwards [smooth] with i hi
    exact fun x hx =>
      ((hi x hx).fderiv_right (m := 0) (by simp)).continuousAt.continuousWithinAt
  refine ⟨cont,?_⟩
  intro x hx
  rw [HasFDerivWithinAt,hasFDerivAtFilter_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,near⟩ := Metric.continuousWithinAt_iff.mp (cont x hx) _ (half_pos hε)
  have close := Metric.tendstoUniformlyOn_iff.mp jets _ (half_pos hε)
  have cell := convex.inter (convex_ball x r)
  filter_upwards [inter_mem_nhdsWithin S (Metric.ball_mem_nhds x hr)] with y hy
  apply le_of_tendsto (((value y hy.1).sub (value x hx)).sub_const (J x (y-x))).norm
  filter_upwards [smooth,close] with i hi hJ
  refine cell.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hi z hz.1).differentiableAt (by simp)) ?_ ⟨hx,Metric.mem_ball_self hr⟩ hy
  intro z hz
  rw [← dist_eq_norm]
  calc
    dist (fderiv ℝ (W i) z) (J x) ≤
        dist (fderiv ℝ (W i) z) (J z) + dist (J z) (J x) := dist_triangle _ _ _
    _ ≤ ε/2 + ε/2 := add_le_add (by rw [dist_comm]; exact (hJ z hz.1).le)
      (near hz.1 (Metric.mem_ball.mp hz.2)).le
    _ = ε := add_halves ε

end Cusp.Cartesian
