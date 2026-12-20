import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.NormedSpace.OperatorNorm.Completeness

/-!
# Weak limits of bounded families in a Hilbert space

Keep the same ultrafilter for every spatial derivative. Riesz representation
puts each family in a ball of the dual space. Compactness in the topology
of pointwise convergence gives a limit in that ball. Riesz representation
then turns convergence on vectors into convergence against all continuous
linear functionals.
-/
namespace Cusp.Reg
open Filter Metric InnerProductSpace
open scoped Topology RealInnerProductSpace

theorem bounded_weak_limit_ultrafilter {ι F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (u : ι → F) (U : Ultrafilter ι)
    {B : ℝ} (bound : ∀ᶠ i in (U : Filter ι), ‖u i‖ ≤ B) :
    ∃ v : F, ‖v‖ ≤ B ∧ ∀ φ : F →L[ℝ] ℝ,
      Tendsto (fun i => φ (u i)) (U : Filter ι) (𝓝 (φ v)) := by
  let p : ι → F → ℝ := fun i => toDual ℝ F (u i)
  have compact := ContinuousLinearMap.isCompact_image_coe_closedBall (0 : F →L[ℝ] ℝ) B
  have mem : DFunLike.coe '' closedBall (0 : F →L[ℝ] ℝ) B ∈ U.map p := by
    apply Ultrafilter.mem_map.mpr
    filter_upwards [bound] with i hi
    refine ⟨toDual ℝ F (u i),?_,rfl⟩
    rwa [mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map]
  obtain ⟨_,⟨g,hg,rfl⟩,conv⟩ := compact.ultrafilter_le_nhds' _ mem
  obtain ⟨v,rfl⟩ := (toDual ℝ F).surjective g
  rw [mem_closedBall,dist_zero_right,LinearIsometryEquiv.norm_map] at hg
  refine ⟨v,hg,?_⟩
  intro φ
  obtain ⟨w,rfl⟩ := (toDual ℝ F).surjective φ
  have point : Tendsto p (U : Filter ι) (𝓝 (⇑(toDual ℝ F v))) := conv
  simpa only [p,toDual_apply,real_inner_comm w] using tendsto_pi_nhds.mp point w

theorem bounded_weak_limit {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (u : ℕ → F) {B : ℝ} (bound : ∀ᶠ i in atTop, ‖u i‖ ≤ B) :
    ∃ v : F, ‖v‖ ≤ B ∧ ∀ φ : F →L[ℝ] ℝ,
      Tendsto (fun i => φ (u i)) ((Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 (φ v)) :=
  bounded_weak_limit_ultrafilter u (Ultrafilter.of (atTop : Filter ℕ))
    (bound.filter_mono (Ultrafilter.of_le _))

end Cusp.Reg
