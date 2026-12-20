import Mathlib.MeasureTheory.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Prod

namespace Cusp.LocalConstruction

open MeasureTheory

abbrev Cylinder3 (p q : ℝ) := ℝ × AddCircle p × AddCircle q

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

/-- The longitudinal real translation and the two periodic translations
preserve the product of their Lebesgue/Haar volume measures. -/
theorem cylinder3_translation (z : Cylinder3 p q) :
    MeasurePreserving (fun x : Cylinder3 p q => x + z) volume volume := by
  let m : Measure (Cylinder3 p q) :=
    (volume : Measure ℝ).prod ((volume : Measure (AddCircle p)).prod
      (volume : Measure (AddCircle q)))
  change MeasurePreserving (fun x : Cylinder3 p q => x + z) m m
  have hx := measurePreserving_add_right (volume : Measure ℝ) z.1
  have hy := measurePreserving_add_right (volume : Measure (AddCircle p)) z.2.1
  have hw := measurePreserving_add_right (volume : Measure (AddCircle q)) z.2.2
  have hyw : MeasurePreserving (fun x : AddCircle p × AddCircle q => x + z.2)
      ((volume : Measure (AddCircle p)).prod (volume : Measure (AddCircle q)))
      ((volume : Measure (AddCircle p)).prod (volume : Measure (AddCircle q))) := by
    refine ⟨measurable_add_const _, ?_⟩
    change Measure.map (Prod.map (fun x => x + z.2.1) (fun x => x + z.2.2)) _ = _
    rw [← Measure.map_prod_map _ _ hy.measurable hw.measurable, hy.map_eq, hw.map_eq]
  refine ⟨measurable_add_const _, ?_⟩
  change Measure.map (Prod.map (fun x => x + z.1) (fun x => x + z.2)) m = m
  dsimp only [m]
  rw [← Measure.map_prod_map _ _ hx.measurable hyw.measurable, hx.map_eq, hyw.map_eq]

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem cylinder3_translation_joint :
    Measurable (fun pr : Cylinder3 p q × Cylinder3 p q => pr.1 + pr.2) :=
  measurable_fst.add measurable_snd

/-- View three real displacements as translations of the cylinder. -/
def liftDisplacement (z : ℝ × ℝ × ℝ) : Cylinder3 p q :=
  (z.1, (z.2.1 : AddCircle p), (z.2.2 : AddCircle q))

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem measurable_liftDisplacement :
    Measurable (liftDisplacement (p := p) (q := q)) :=
  measurable_fst.prodMk
    ((AddCircle.continuous_mk' (p := p)).measurable.comp (measurable_fst.comp measurable_snd) |>.prodMk
      ((AddCircle.continuous_mk' (p := q)).measurable.comp (measurable_snd.comp measurable_snd)))

end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.cylinder3_translation
