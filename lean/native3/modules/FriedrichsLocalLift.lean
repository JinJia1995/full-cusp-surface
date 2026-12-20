import FriedrichsActualKernels

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal ContDiff Convolution Topology

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

theorem covered_transverse_cell_preserves (b c : ℝ) :
    MeasurePreserving (cover3 (p := p) (q := q))
      (volume.restrict (coordinates3 ⁻¹' (univ ×ˢ (Icc b (b+p) ×ˢ Icc c (c+q))))) volume := by
  let S : Set (ℝ × ℝ × ℝ) := univ ×ˢ (Icc b (b+p) ×ˢ Icc c (c+q)) 
  have hcell : MeasurableSet S :=
    MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hcircle (d l : ℝ) [Fact (0 < l)] :
      MeasurePreserving (fun x : ℝ => (x : AddCircle l))
        (volume.restrict (Icc d (d+l))) volume := by
    rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm]
    exact AddCircle.measurePreserving_mk l d
  have h : MeasurePreserving (liftDisplacement (p := p) (q := q))
      (volume.restrict S) volume := by
    dsimp only [S]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod
      ((hcircle b p).prod (hcircle c q))
  exact h.comp (coordinates3_preserves.restrict_preimage hcell)

variable {E : Type} [NormedAddCommGroup E]

theorem locallyIntegrable_cover3 {v : Cylinder3 p q → E}
    (hv : MemLp v 2 volume) : LocallyIntegrable (v ∘ cover3) volume := by
  intro x
  let b := x 1 - p/2
  let c := x 2 - q/2
  let S := coordinates3 ⁻¹' (univ ×ˢ (Icc b (b+p) ×ˢ Icc c (c+q)))
  have hp : 0 < p := Fact.out
  have hq : 0 < q := Fact.out
  have hS : S ∈ 𝓝 x := by
    let U : Set (Point 2) := {y | y 1 ∈ Ioo b (b+p)} ∩ {y | y 2 ∈ Ioo c (c+q)}
    have hUo : IsOpen U :=
      (isOpen_Ioo.preimage (continuous_apply 1)).inter
        (isOpen_Ioo.preimage (continuous_apply 2))
    have hUx : x ∈ U := by
      change (b < x 1 ∧ x 1 < b+p) ∧ c < x 2 ∧ x 2 < c+q
      dsimp [b, c]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    refine Filter.mem_of_superset (hUo.mem_nhds hUx) ?_
    rintro y ⟨hy₁, hy₂⟩
    exact ⟨mem_univ _, Ioo_subset_Icc_self hy₁, Ioo_subset_Icc_self hy₂⟩
  let B := Metric.closedBall x 1
  have hB : B ∈ 𝓝 x := Metric.closedBall_mem_nhds x zero_lt_one
  have hLp : MemLp (v ∘ cover3) 2 (volume.restrict S) :=
    hv.comp_measurePreserving (covered_transverse_cell_preserves b c)
  have hRest : MemLp (v ∘ cover3) 2 (volume.restrict (B ∩ S)) :=
    hLp.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)
  letI : IsFiniteMeasure (volume.restrict (B ∩ S)) := ⟨
    (Measure.restrict_apply_univ _).trans_lt
      ((measure_mono Set.inter_subset_left).trans_lt
        (isCompact_closedBall x 1).measure_lt_top)⟩
  exact ⟨B ∩ S, Filter.inter_mem hB hS, hRest.integrable (by norm_num)⟩

variable [InnerProductSpace ℝ E]

/-- Every spatial smoothing of an L² cylindrical input has an everywhere
smooth representative on the Euclidean cover. -/
theorem coveredKernel_contDiff {k : Point 2 → ℝ} {v : Cylinder3 p q → E}
    (hk : HasCompactSupport k) (hs : ContDiff ℝ ∞ k) (hv : MemLp v 2 volume) :
    ContDiff ℝ ∞ (coveredKernel k v ∘ cover3) := by
  change ContDiff ℝ ∞ (fun z => coveredKernel k v (cover3 z))
  simp_rw [coveredKernel_pullback]
  exact hk.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    hs (locallyIntegrable_cover3 hv)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.locallyIntegrable_cover3
#print axioms Cusp.LocalConstruction.coveredKernel_contDiff
