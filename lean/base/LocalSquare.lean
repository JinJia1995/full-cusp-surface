import Strip
import Mathlib.Analysis.Convolution
import Mathlib.Topology.MetricSpace.ThickenedIndicator

/-!
# Localizing a square-integrable field near a compact set

We restrict the field to a closed neighborhood of the compact set.
The indicators of these neighborhoods converge pointwise to the
indicator of the compact set itself. On the neighborhood of radius one
the squared norm is integrable, so dominated convergence controls the
extra integral. The same radius works for every translation of every
point of the compact set.
-/
namespace Cusp.Cartesian
open Strip Set Filter MeasureTheory
open scoped Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E]

theorem local_square_integrable (g : Point n → E)
    (hg : ∀ K : Set (Point n), IsCompact K → MemLp g 2 (volume.restrict K)) :
    LocallyIntegrable g volume ∧ LocallyIntegrable (fun x => ‖g x‖^2) volume := by
  constructor
  · refine locallyIntegrable_iff.mpr fun K hK => ?_
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
    exact (hg K hK).integrable (by norm_num)
  · refine locallyIntegrable_iff.mpr fun K hK => ?_
    have finite := (hg K hK).norm
    simpa only [Pi.mul_apply, Pi.mul_def, ← sq] using finite.integrable_mul finite

theorem local_square_cut (g : Point n → E)
    (hg : ∀ K : Set (Point n), IsCompact K → MemLp g 2 (volume.restrict K))
    (K : Set (Point n)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ f : Point n → E, MemLp f 2 volume ∧
      (∀ x ∈ K, ∀ y, ‖y‖ < r → f (x-y) = g (x-y)) ∧
      (∫ x, ‖f x‖^2) ≤ (∫ x in K, ‖g x‖^2) + ε := by
  let F := fun x => ‖g x‖^2
  let H := fun r => (Metric.cthickening r K).indicator F
  have nonneg : 0 ≤ F := fun _ => sq_nonneg _
  have finite (r : ℝ) : Integrable (H r) volume :=
    (integrable_indicator_iff Metric.isClosed_cthickening.measurableSet).mpr
      ((local_square_integrable g hg).2.integrableOn_isCompact hK.cthickening)
  have limit : Tendsto (fun r => ∫ x, H r x) (𝓝 0) (𝓝 (∫ x, K.indicator F x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (H 1)
      (Eventually.of_forall fun r => (finite r).aestronglyMeasurable) ?_ (finite 1) ?_
    · filter_upwards [ge_mem_nhds zero_lt_one] with r hr
      refine Eventually.of_forall fun x => ?_
      have pos : 0 ≤ H r x := indicator_nonneg (fun y _ => nonneg y) x
      rw [Real.norm_of_nonneg pos]
      exact indicator_le_indicator_of_subset (Metric.cthickening_mono hr K) nonneg x
    · have conv := tendsto_indicator_cthickening_indicator_closure F K
      rw [hK.isClosed.closure_eq] at conv
      exact Eventually.of_forall (tendsto_pi_nhds.mp conv)
  rw [integral_indicator hK.measurableSet] at limit
  have below : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫ x, H r x) < (∫ x in K, F x) + ε :=
    (limit.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have positive : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,small⟩ := (positive.and below).exists
  let S := Metric.cthickening r K
  have compact : IsCompact S := hK.cthickening
  refine ⟨r,hr,S.indicator g,(memLp_indicator_iff_restrict compact.measurableSet).mpr
    (hg S compact),?_,?_⟩
  · intro x hx y hy
    refine indicator_of_mem (Metric.mem_cthickening_of_dist_le (x-y) x r K hx ?_) _
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact hy.le
  · have eq : (fun x => ‖S.indicator g x‖^2) = H r := by
      funext x
      change ‖S.indicator g x‖^2 = S.indicator F x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx,indicator_of_mem hx]
      · simp [indicator_of_not_mem hx]
    rw [eq]
    exact small.le

end Cusp.Cartesian
