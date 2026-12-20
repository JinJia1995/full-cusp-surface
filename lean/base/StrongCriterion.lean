import StrongHilbert

/-!
# Identifying a weak limit

For each ultrafilter finer than the given filter, boundedness gives
a weak limit in the Hilbert space. If every such limit equals v,
each continuous linear functional converges to its value on v along
the original filter.
-/
namespace Cusp.Reg
open Filter
open scoped Topology

theorem weak_criterion {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {ι : Type} {l : Filter ι} (u : ι → F) (v : F) {B : ℝ}
    (bound : ∀ᶠ i in l, ‖u i‖ ≤ B)
    (identify : ∀ w : F, ∀ p : Ultrafilter ι, ↑p ≤ l →
      (∀ χ : F →L[ℝ] ℝ, Tendsto (fun i => χ (u i)) (p : Filter ι) (𝓝 (χ w))) →
      w = v) :
    ∀ χ : F →L[ℝ] ℝ, Tendsto (fun i => χ (u i)) l (𝓝 (χ v)) := by
  intro χ
  refine (tendsto_iff_ultrafilter _ _ _).mpr ?_
  intro p hp
  obtain ⟨w,_,conv⟩ := bounded_weak_limit_ultrafilter u p (bound.filter_mono hp)
  rw [← identify w p hp conv]
  exact conv χ

end Cusp.Reg
