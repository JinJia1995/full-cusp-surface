import FriedrichsSmoothingPointwise
import Mathlib.MeasureTheory.Measure.Haar.Unique
import FriedrichsCylinderCell
import FriedrichsLift
namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

theorem circle_centered_cell_measurePreserving (p : ℝ) [Fact (0 < p)] :
    MeasurePreserving (fun x : ℝ => (x : AddCircle p))
      (volume.restrict (Icc (-p/2) (p/2))) volume := by
  have h := AddCircle.measurePreserving_mk p (-p/2)
  rw [show -p / 2 + p = p / 2 by ring] at h
  rwa [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := volume)).symm]

def centeredDispCell (p q : ℝ) : Set (ℝ × ℝ × ℝ) :=
  univ ×ˢ (Icc (-p/2) (p/2) ×ˢ Icc (-q/2) (q/2))

theorem centered_displacement_preserves :
    MeasurePreserving (liftDisplacement (p := p) (q := q))
      (volume.restrict (centeredDispCell p q)) volume := by
  rw [centeredDispCell, Measure.volume_eq_prod, ← Measure.prod_restrict,
    Measure.restrict_univ, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    ((circle_centered_cell_measurePreserving p).prod (circle_centered_cell_measurePreserving q))

noncomputable def coordinates3 : Point 2 ≃ᵐ ℝ × ℝ × ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.piFinTwo (fun _ => ℝ)))

theorem coordinates3_preserves :
    MeasurePreserving coordinates3 volume volume :=
  ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_piFinTwo (fun _ => ℝ))).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)

theorem covered_displacement_preserves :
    MeasurePreserving (cover3 (p := p) (q := q))
      (volume.restrict (coordinates3 ⁻¹' centeredDispCell p q)) volume := by
  have hcell : MeasurableSet (centeredDispCell p q) :=
    MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc)
  exact centered_displacement_preserves.comp (coordinates3_preserves.restrict_preimage hcell)

theorem covered_shift_preserves (x : Cylinder3 p q) :
    MeasurePreserving (fun z : Point 2 => x - cover3 z)
      (volume.restrict (coordinates3 ⁻¹' centeredDispCell p q)) volume := by
  have hn : MeasurePreserving (fun z : Cylinder3 p q => -z) volume volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      ((Measure.measurePreserving_neg (volume : Measure (AddCircle p))).prod
        (Measure.measurePreserving_neg (volume : Measure (AddCircle q))))
  simpa only [Function.comp_apply, sub_eq_add_neg, add_comm x] using
    (cylinder3_translation x).comp (hn.comp covered_displacement_preserves)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem coveredKernel_pointwise (k : Point 2 → ℝ) (v : Cylinder3 p q → E)
    (hk : Measurable k) (hv : StronglyMeasurable v)
    (hs : ∀ z ∉ coordinates3 ⁻¹' centeredDispCell p q, k z = 0)
    (x : Cylinder3 p q) :
    ‖coveredKernel k v x‖ₑ ≤
      eLpNorm k 2 (volume.restrict (coordinates3 ⁻¹' centeredDispCell p q)) *
      eLpNorm v 2 volume :=
  smoothing_pointwise_of_cell _ _ k v (covered_shift_preserves x) hk hv hs
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.coveredKernel_pointwise
