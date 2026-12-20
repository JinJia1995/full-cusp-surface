import FriedrichsCylinderShift
import Mathlib.MeasureTheory.Constructions.Pi

namespace Cusp.LocalConstruction
open MeasureTheory Set
open scoped ENNReal

/-- Including the endpoint at 0 has no effect on the measure sent to the
circle. In particular the circle is not given unit-normalized measure. -/
theorem circle_closed_cell_measurePreserving (p : ℝ) [Fact (0 < p)] :
    MeasurePreserving (fun x : ℝ => (x : AddCircle p))
      (volume.restrict (Icc 0 p)) volume := by
  have h := AddCircle.measurePreserving_mk p 0
  rw [zero_add] at h
  have heq : Icc (0 : ℝ) p =ᵐ[volume] Ioc 0 p := Ioc_ae_eq_Icc.symm
  rw [Measure.restrict_congr_set heq]
  exact h

/-- Quotienting the two closed period intervals sends the product cell
measure exactly to the cylinder volume. -/
theorem cylinder_closed_cell_measurePreserving (p q : ℝ)
    [Fact (0 < p)] [Fact (0 < q)] :
    MeasurePreserving (liftDisplacement (p := p) (q := q))
      ((volume : Measure ℝ).prod
        ((volume.restrict (Icc (0 : ℝ) p)).prod (volume.restrict (Icc 0 q)))) volume := by
  have hp := circle_closed_cell_measurePreserving p
  have hq := circle_closed_cell_measurePreserving q
  have hxy := hp.prod hq
  exact (MeasurePreserving.id volume).prod hxy

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_closed_cell_measurePreserving

namespace Cusp.LocalConstruction
open MeasureTheory Set

/-- The transverse `Fin 2` cell used for the Cartesian slice norm maps
to the two-torus with exactly the same measure. -/
theorem finTwo_closed_cell_measurePreserving
    (period : Fin 2 → ℝ) [Fact (0 < period 0)] [Fact (0 < period 1)] :
    MeasurePreserving
      (fun x : Icc (0 : Fin 2 → ℝ) period =>
        ((x.val 0 : AddCircle (period 0)), (x.val 1 : AddCircle (period 1))))
      (Measure.comap Subtype.val volume)
      ((volume : Measure (AddCircle (period 0))).prod (volume : Measure (AddCircle (period 1)))) := by
  let m (i : Fin 2) := (volume : Measure ℝ).restrict (Icc 0 (period i))
  have hm : (volume : Measure (Fin 2 → ℝ)).restrict (Icc 0 period) = Measure.pi m := by
    rw [volume_pi, ← Set.pi_univ_Icc, Measure.restrict_pi_pi]
    rfl
  have hval : MeasurePreserving
      (Subtype.val : Icc (0 : Fin 2 → ℝ) period → (Fin 2 → ℝ))
      (Measure.comap Subtype.val volume) (Measure.pi m) :=
    ⟨measurable_subtype_coe, (map_comap_subtype_coe measurableSet_Icc volume).trans hm⟩
  have hpair := measurePreserving_piFinTwo m
  have hcircle :=
    (circle_closed_cell_measurePreserving (period 0)).prod
      (circle_closed_cell_measurePreserving (period 1))
  exact hcircle.comp (hpair.comp hval)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.finTwo_closed_cell_measurePreserving
