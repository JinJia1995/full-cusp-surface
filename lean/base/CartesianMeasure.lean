import CartesianAxes

/-!
# Volume on the Cartesian cylinder

A point on the cylinder has a real longitudinal coordinate and a transverse
coordinate in a period cell. The index used for the physical solution also
retains the old longitudinal label. We fix that label at zero and push
forward the product measure. In particular, the volume of a slab is its
length times the product of the transverse periods, independently of R.
-/
namespace Cusp.Cartesian
open Set MeasureTheory
noncomputable section

variable {n : ℕ} {R : ℝ}

def transverseVolume (period : Fin n → ℝ) : Measure (Icc (0 : Fin n → ℝ) period) :=
  Measure.comap Subtype.val volume

instance transverseVolume_finite (period : Fin n → ℝ) :
    IsFiniteMeasure (transverseVolume period) where
  measure_univ_lt_top := by
    unfold transverseVolume
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
      Subtype.range_coe]
    exact isCompact_Icc.measure_lt_top

theorem transverseVolume_univ (period : Fin n → ℝ) :
    transverseVolume period univ = ∏ i, ENNReal.ofReal (period i) := by
  unfold transverseVolume
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, image_univ,
    Subtype.range_coe, Real.volume_Icc_pi]
  simp

def cylinderIndex (hr : 0 < R) (period : Fin n → ℝ)
    (z : ℝ × Icc (0 : Fin n → ℝ) period) :
    ℝ × Icc (lower R) (upper R period) :=
  (z.1, ⟨Fin.cases 0 z.2.val, by
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => exact neg_nonpos.mpr hr.le
      | succ i => exact z.2.property.1 i
    · intro i
      cases i using Fin.cases with
      | zero => exact hr.le
      | succ i => exact z.2.property.2 i⟩)

theorem cylinderIndex_continuous (hr : 0 < R) (period : Fin n → ℝ) :
    Continuous (cylinderIndex hr period) := by
  refine continuous_fst.prodMk (Continuous.subtype_mk (continuous_pi ?_) _)
  intro i
  cases i using Fin.cases with
  | zero => exact continuous_const
  | succ i => exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)

def cylinderVolume (hr : 0 < R) (period : Fin n → ℝ) (_hp : ∀ i, 0 < period i) :
    Measure (ℝ × Icc (lower R) (upper R period)) :=
  ((volume : Measure ℝ).prod (transverseVolume period)).map (cylinderIndex hr period)

variable (hr : 0 < R) (period : Fin n → ℝ) (hp : ∀ i, 0 < period i)

theorem cylinderVolume_fst {s : Set ℝ} (hs : MeasurableSet s) :
    cylinderVolume hr period hp (Prod.fst ⁻¹' s) =
      volume s * transverseVolume period univ := by
  unfold cylinderVolume
  rw [Measure.map_apply (cylinderIndex_continuous hr period).measurable (measurable_fst hs)]
  have pre : cylinderIndex hr period ⁻¹' (Prod.fst ⁻¹' s) = s ×ˢ univ := by
    ext z
    exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩
  rw [pre,Measure.prod_prod]

theorem cylinderVolume_slab (a b : ℝ) :
    cylinderVolume hr period hp (Prod.fst ⁻¹' Icc a b) =
      ENNReal.ofReal (b-a) * ∏ i, ENNReal.ofReal (period i) := by
  rw [cylinderVolume_fst hr period hp measurableSet_Icc,Real.volume_Icc,transverseVolume_univ]

instance cylinderVolume_locallyFinite : IsLocallyFiniteMeasure (cylinderVolume hr period hp) where
  finiteAtNhds z := by
    refine ⟨Prod.fst ⁻¹' Icc (z.1 - 1) (z.1 + 1), ?_, ?_⟩
    · exact continuous_fst.continuousAt.preimage_mem_nhds
        (Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_one _))
    · rw [cylinderVolume_fst hr period hp measurableSet_Icc]
      exact ENNReal.mul_lt_top isCompact_Icc.measure_lt_top (measure_lt_top _ _)

theorem cylinderVolume_pos {a b : ℝ} (hab : a < b) :
    0 < cylinderVolume hr period hp (Prod.fst ⁻¹' Icc a b) := by
  rw [cylinderVolume_slab]
  exact pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    (Finset.prod_ne_zero_iff.mpr fun i _ => (ENNReal.ofReal_pos.mpr (hp i)).ne'))

theorem cylinderVolume_integral {F : ℝ × Icc (lower R) (upper R period) → ℝ}
    (hF : Integrable F (cylinderVolume hr period hp)) :
    (∫ z, F z ∂cylinderVolume hr period hp) =
      ∫ x : ℝ, ∫ y, F (cylinderIndex hr period (x,y)) ∂transverseVolume period := by
  unfold cylinderVolume at hF ⊢
  have hm := (cylinderIndex_continuous hr period).measurable
  rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]
  exact integral_prod _ (hF.comp_measurable hm)

end
end Cusp.Cartesian
