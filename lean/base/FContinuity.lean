import SliceData

/-!
# Continuity of the full strip norm

The graph and position perturbations are evaluated on moving slices.
We define their size before imposing any temporary upper bound. For
continuity, restrict time to a closed interval of positive spacing.
Joint continuity then supplies a single dominating constant for each
density on that interval times the entire spatial strip.
-/

namespace Cusp.StripNorm
open MeasureTheory Set Weights Chain Frame
open scoped ContDiff
noncomputable section

variable {ι κ D E Ω : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω]

/-- The same sum as total, with the minimum and spacing supplied
directly and with no prior upper bound on the resulting norm. -/
def stripSize (m : Measure Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ) (d N : ℕ)
    (e : κ → D) (t : κ) (X : ℝ → Ω → D) (u : D → Q ι E) (f : D → ℝ) (s : ℝ) : ℝ :=
  Real.sqrt (∑ α ∈ words κ N, ρ (μ s) (s₀ d) α.length (α.count t) ^ 2 *
    ∫ z, density N α.length (J s z) (mixed e α u (X s z)) (mixed e α f (X s z)) ∂m)

theorem stripSize_nonneg (m : Measure Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ) (d N : ℕ)
    (e : κ → D) (t : κ) (X : ℝ → Ω → D) (u : D → Q ι E) (f : D → ℝ) (s : ℝ) :
    0 ≤ stripSize m μ J d N e t X u f s := Real.sqrt_nonneg _

theorem stripSize_sq (m : Measure Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ) (d N : ℕ)
    (e : κ → D) (t : κ) (X : ℝ → Ω → D) (u : D → Q ι E) (f : D → ℝ) (s : ℝ)
    (hj : ∀ z, 0 < J s z) :
    stripSize m μ J d N e t X u f s ^ 2 =
      ∑ α ∈ words κ N, ρ (μ s) (s₀ d) α.length (α.count t) ^ 2 *
        ∫ z, density N α.length (J s z) (mixed e α u (X s z)) (mixed e α f (X s z)) ∂m := by
  apply Real.sq_sqrt
  refine Finset.sum_nonneg fun α _ => mul_nonneg (sq_nonneg _) (integral_nonneg ?_)
  intro z
  exact (base_nonneg _ _).trans (base_le _ _ (hj z).le)

variable [TopologicalSpace Ω] [BorelSpace Ω] [CompactSpace Ω]

/-- A compact parameter space also allows the time interval to be empty. -/
theorem continuous_parametric_integral (m : Measure Ω) [IsFiniteMeasure m]
    {I : Type*} [TopologicalSpace I] [CompactSpace I] [FirstCountableTopology I] {g : I → Ω → ℝ}
    (hg : Continuous (Function.uncurry g)) :
    Continuous (fun s => ∫ z, g s z ∂m) := by
  obtain ⟨M,hM⟩ := (isCompact_univ (X := I × Ω)).exists_bound_of_continuousOn hg.continuousOn
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const M) ?_
  · intro s
    have hs : Continuous (g s) := hg.comp (continuous_const.prodMk continuous_id)
    exact hs.aestronglyMeasurable
  · exact fun s => Filter.Eventually.of_forall fun z => hM (s,z) (mem_univ _)
  · exact Filter.Eventually.of_forall fun z => hg.comp (continuous_id.prodMk continuous_const)

variable {a b : ℝ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {X : ℝ → Ω → D}
  {u : D → Q ι E} {f : D → ℝ}

/-- Only on the specified interval do the weights and the highest
order reciprocal spacing need to be continuous. -/
theorem strip_continuous (m : Measure Ω) [IsFiniteMeasure m] (d N : ℕ)
    (e : κ → D) (t : κ) (hμ : ContinuousOn μ (Icc a b)) (hp : ∀ s ∈ Icc a b, 0 < μ s)
    (hJ : Continuous (Function.uncurry J)) (hj : ∀ s ∈ Icc a b, ∀ z, 0 < J s z)
    (hX : Continuous (Function.uncurry X)) (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f) :
    ContinuousOn (stripSize m μ J d N e t X u f) (Icc a b) := by
  have hin : Continuous (fun p : Icc a b × Ω => ((p.1 : ℝ), p.2)) :=
    (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have cx : Continuous (fun p : Icc a b × Ω => X p.1 p.2) := hX.comp hin
  have cj : Continuous (fun p : Icc a b × Ω => J p.1 p.2) := hJ.comp hin
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun s : Icc a b => stripSize m μ J d N e t X u f s)
  unfold stripSize
  apply Continuous.sqrt
  refine continuous_finset_sum _ fun α _ => ?_
  have hw : Continuous (fun s : Icc a b => ρ (μ s) (s₀ d) α.length (α.count t)) :=
    hμ.restrict.rpow_const fun s => Or.inl (hp s s.property).ne'
  refine (hw.pow 2).mul ?_
  apply continuous_parametric_integral m (g := fun (s : Icc a b) z =>
    density N α.length (J s z) (mixed e α u (X s z)) (mixed e α f (X s z)))
  exact density_cont ((Composition.smooth e α hu).continuous.comp cx)
    ((Composition.smooth e α hf).continuous.comp cx) cj
    (fun p => (hj p.1 p.1.property p.2).ne') _ _

end
end Cusp.StripNorm
