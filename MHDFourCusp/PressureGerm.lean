import MHDFourCusp.LocalPressure

/-!
# Changing a representative of the inverse pressure map

The equations and the normal gap use only the germ of the inverse
at the pressure event. This permits a single scalar to be chosen
by a global uniqueness test.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Filter Topology
open Divergence (Point Field Scalar)
open scoped ContDiff

variable {u : Field} {φ ψ : Scalar} {e : Eigen} {z x : Point} {c δ : ℝ}

theorem same_graph (u : Field) (e : Eigen) (he : ψ =ᶠ[𝓝 z] φ) :
    (Chart.mk u ψ e).graph =ᶠ[𝓝 z] (Chart.mk u φ e).graph := by
  filter_upwards [he] with p hp
  simp only [graph,hp]

theorem same_data (u : Field) (e : Eigen) (he : ψ =ᶠ[𝓝 z] φ) :
    (Chart.mk u ψ e).data z = (Chart.mk u φ e).data z := by
  have hu : (Chart.mk u ψ e).U =ᶠ[𝓝 z] (Chart.mk u φ e).U :=
    (same_graph u e he).mono (fun _ h => congrArg u h)
  simp only [data,J,K,W,V,args,D,he.fderiv_eq (𝕜 := ℝ),
    hu.eq_of_nhds,hu.fderiv_eq (𝕜 := ℝ)]

theorem same_valid (he : ψ =ᶠ[𝓝 z] φ) (h : (Chart.mk u φ e).Valid z) :
    (Chart.mk u ψ e).Valid z := by
  have hg := same_graph u e he
  have hu : (Chart.mk u ψ e).U =ᶠ[𝓝 z] (Chart.mk u φ e).U :=
    hg.mono (fun _ h => congrArg u h)
  have ha : (Chart.mk u ψ e).args z = (Chart.mk u φ e).args z := by
    simp only [args,K,D,he.fderiv_eq (𝕜 := ℝ),hu.eq_of_nhds]
  have hj : (Chart.mk u ψ e).J z = (Chart.mk u φ e).J z := by
    simp only [J,D,he.fderiv_eq (𝕜 := ℝ)]
  refine ⟨?_,?_,h.graph.congr_of_eventuallyEq he,?_,?_,?_⟩
  · rw [hg.eq_of_nhds]; exact h.solution
  · rw [hg.eq_of_nhds]; exact h.physical
  · rw [hj]; exact h.positive
  · obtain ⟨a,ha⟩ := h.coordinate
    refine ⟨a,?_⟩
    filter_upwards [hu,ha] with y hy h₁
    rw [hy]
    exact h₁
  · rw [ha]; exact h.eigen

theorem WithGap.transport (h : (Chart.mk u φ e).WithGap c x δ)
    (he : ψ =ᶠ[𝓝 (forward u e.ℓ c x)] φ) : (Chart.mk u ψ e).WithGap c x δ := by
  have hg := same_graph u e he
  have ht : ContinuousAt (forward u e.ℓ c) x := h.forward_smooth.continuousAt
  refine ⟨⟨⟨h.smooth.congr_of_eventuallyEq he,?_,?_⟩,?_⟩,?_⟩
  · filter_upwards [ht.tendsto.eventually hg,h.left] with y hy h₁
    exact hy.trans h₁
  · filter_upwards [hg,h.right] with y hy h₁
    rw [hy]; exact h₁
  · filter_upwards [he.eventuallyEq_nhds,h.regular] with y hy h₁
    exact same_valid hy h₁
  · filter_upwards [he.eventuallyEq_nhds,h.invertible] with y hy h₁
    rw [frame,same_data u e hy]
    exact h₁

end MHDFourCusp.MHD.PressureRows.Chart
end
