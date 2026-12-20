import FriedrichsCylinderCell
import CartesianMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

namespace Cusp.LocalConstruction

open MeasureTheory Set Cusp.Cartesian
open scoped ENNReal

variable {R : ℝ} (hr : 0 < R) (p : Fin 2 → ℝ) (hp : ∀ i, 0 < p i)

def repoCellToCylinder (z : ℝ × Icc (lower R) (upper R p)) :
    Cylinder3 (p 0) (p 1) :=
  (z.1, (z.2.val (0 : Fin 2).succ : AddCircle (p 0)),
    (z.2.val (1 : Fin 2).succ : AddCircle (p 1)))

/-- Exact transfer from the repository's Cartesian measure, including the
auxiliary label fixed at zero, to the quotient cylinder. -/
theorem repo_cell_measurePreserving [Fact (0 < p 0)] [Fact (0 < p 1)] :
    MeasurePreserving (repoCellToCylinder p) (cylinderVolume hr p hp) volume := by
  have hc : Measurable (repoCellToCylinder p (R := R)) :=
    measurable_fst.prodMk
      ((AddCircle.measurable_mk'.comp
        ((measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_snd))).prodMk
        (AddCircle.measurable_mk'.comp
        ((measurable_pi_apply _).comp (measurable_subtype_coe.comp measurable_snd))))
  refine ⟨hc, ?_⟩
  rw [cylinderVolume, Measure.map_map hc (cylinderIndex_continuous hr p).measurable]
  letI : IsFiniteMeasure (Measure.comap (Subtype.val : Icc (0 : Fin 2 → ℝ) p → _) volume) :=
    transverseVolume_finite p
  have h := (MeasurePreserving.id (volume : Measure ℝ)).prod (finTwo_closed_cell_measurePreserving p)
  exact h.map_eq

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_cell_measurePreserving
