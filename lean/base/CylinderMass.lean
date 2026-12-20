import NativeRun

/-!
# Spatial mass under a compact change of the field

Equality of physical germs outside a compact set identifies all the
spatial derivatives there. The set where the two densities differ is
open, hence measurable, and has finite measure by compact containment.
A constant bound on that set suffices to transfer integrability.
-/
namespace Cusp.StripNorm
open Set Filter MeasureTheory Entry Chain
open scoped Topology ContDiff

variable {κ E : Type} {D Z : Type*} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem density_continuous (e : κ → D) (t : κ) (N : ℕ) (U V : D → E)
    (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V) :
    Continuous (spatialDensity e t N U V) := by
  unfold spatialDensity
  exact continuous_finset_sum _ fun α _ =>
    (((Composition.smooth e α su).continuous.sub (Composition.smooth e α sv).continuous).norm.pow 2)

variable [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]

theorem integrable_of_exterior (e : κ → D) (t : κ) (N : ℕ) (m : Measure Z)
    [IsLocallyFiniteMeasure m] (Y : Z → D) (cont : Continuous Y) (U V base : D → E)
    (su : ContDiff ℝ ∞ U) (sv : ContDiff ℝ ∞ V) (sb : ContDiff ℝ ∞ base)
    {S : Set Z} (compact : IsCompact S)
    (outside : ∀ z, z ∉ S → U =ᶠ[𝓝 (Y z)] V)
    (finite : Integrable (fun z => spatialDensity e t N V base (Y z)) m) :
    Integrable (fun z => spatialDensity e t N U base (Y z)) m := by
  let F := spatialDensity e t N U base ∘ Y
  let G := spatialDensity e t N V base ∘ Y
  have hf : Continuous F := (density_continuous e t N U base su sb).comp cont
  have hg : Continuous G := (density_continuous e t N V base sv sb).comp cont
  let A := {z | F z ≠ G z}
  have measurable : MeasurableSet A := (isOpen_ne_fun hf hg).measurableSet
  have sub : A ⊆ S := by
    intro z hz
    by_contra out
    apply hz
    unfold F G Function.comp spatialDensity
    refine Finset.sum_congr rfl ?_
    intro α _
    rw [(Germ.mixed_eventuallyEq e α (outside z out)).eq_of_nhds]
  obtain ⟨C,bound⟩ := compact.exists_bound_of_continuousOn hf.continuousOn
  have small : m A < ⊤ := (measure_mono sub).trans_lt compact.measure_lt_top
  have localBound : Integrable (A.indicator (fun _ => C)) m :=
    (integrable_indicator_iff measurable).mpr (integrableOn_const.mpr (Or.inr small))
  have globalBound : Integrable (fun z => A.indicator (fun _ => C) z + ‖G z‖) m :=
    localBound.add finite.norm
  refine globalBound.mono' hf.aestronglyMeasurable (Eventually.of_forall ?_)
  intro z
  by_cases hz : z ∈ A
  · rw [indicator_of_mem hz]
    exact (bound z (sub hz)).trans (le_add_of_nonneg_right (norm_nonneg _))
  · have eq : F z = G z := not_ne_iff.mp hz
    rw [indicator_of_not_mem hz,zero_add]
    exact (congrArg norm eq).le

end Cusp.StripNorm
