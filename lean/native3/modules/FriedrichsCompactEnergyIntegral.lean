import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular

namespace Cusp.LocalConstruction
open Set Filter MeasureTheory
open scoped Topology

/-- Local differentiation of a spatially compact energy. No global
integrability of a higher derivative of the uncut density is required. -/
theorem compact_energy_hasDerivAt
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ]
    {I : Set ℝ} (hI : IsOpen I) {t : ℝ} (ht : t ∈ I)
    {K : Set X} [T2Space X] (hK : IsCompact K)
    (F G : ℝ → X → ℝ)
    (hF : ∀ r ∈ I, Continuous (F r))
    (hG : ContinuousOn (fun z : ℝ × X => G z.1 z.2) (I ×ˢ univ))
    (hzero : ∀ r ∈ I, ∀ x ∉ K, F r x = 0 ∧ G r x = 0)
    (hd : ∀ r ∈ I, ∀ x, HasDerivAt (fun a => F a x) (G r x) r) :
    Integrable (G t) μ ∧
    HasDerivAt (fun r => ∫ x, F r x ∂μ) (∫ x, G t x ∂μ) t := by
  obtain ⟨ε,hε,hεI⟩ := Metric.isOpen_iff.mp hI t ht
  let S := Metric.closedBall t (ε/2) ×ˢ K
  have hS : IsCompact S := (isCompact_closedBall _ _).prod hK
  have hs : S ⊆ I ×ˢ univ := fun z hz =>
    ⟨hεI (Metric.closedBall_subset_ball (by linarith) hz.1), mem_univ _⟩
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn (hG.mono hs)
  have hMe : MeasurableSet K := hK.isClosed.measurableSet
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := K.indicator (fun _ => max M 0)) (show 0 < ε/2 by linarith)
    ?_ ?_ ?_ ?_ ?_ ?_
  · filter_upwards [hI.mem_nhds ht] with r hr
    exact (hF r hr).aestronglyMeasurable
  · have hsupport : HasCompactSupport (F t) :=
      hK.of_isClosed_subset isClosed_closure
        (closure_minimal (fun x hx => by by_contra hn; exact hx (hzero t ht x hn).1) hK.isClosed)
    exact (hF t ht).integrable_of_hasCompactSupport hsupport
  · have hGc : Continuous (G t) := by
      apply continuous_iff_continuousAt.mpr
      intro x
      apply ContinuousWithinAt.continuousAt (s := univ) _ (by simp)
      exact (hG.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨ht,mem_univ _⟩)) x (mem_univ _)
    exact hGc.aestronglyMeasurable
  · filter_upwards with x
    intro r hr
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx]
      exact (hM (r,x) ⟨Metric.ball_subset_closedBall hr,hx⟩).trans (le_max_left _ _)
    · rw [indicator_of_not_mem hx,(hzero r (hεI (Metric.ball_subset_ball (by linarith) hr)) x hx).2,norm_zero]
  · rw [integrable_indicator_iff hMe]
    exact integrableOn_const.mpr (Or.inr hK.measure_lt_top)
  · exact Eventually.of_forall fun x r hr =>
      hd r (hεI (Metric.ball_subset_ball (by linarith) hr)) x

end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.compact_energy_hasDerivAt
