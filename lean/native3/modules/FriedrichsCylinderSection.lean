import FriedrichsActualKernels
import PeriodicData

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

def cylinderSection (x : Cylinder3 p q) : Point 2 :=
  ![x.1, (AddCircle.measurableEquivIoc p 0 x.2.1).val,
    (AddCircle.measurableEquivIoc q 0 x.2.2).val]

theorem measurable_cylinderSection : Measurable (cylinderSection (p := p) (q := q)) := by
  apply measurable_pi_lambda
  intro j
  fin_cases j
  · exact measurable_fst
  · exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc p 0).measurable.comp
      (measurable_fst.comp measurable_snd))
  · exact measurable_subtype_coe.comp ((AddCircle.measurableEquivIoc q 0).measurable.comp
      (measurable_snd.comp measurable_snd))

@[simp] theorem cover3_cylinderSection (x : Cylinder3 p q) :
    cover3 (cylinderSection x) = x := by
  have h (l : ℝ) [Fact (0 < l)] (a : AddCircle l) :
      ((AddCircle.measurableEquivIoc l 0 a).val : AddCircle l) = a :=
    (AddCircle.measurableEquivIoc l 0).symm_apply_apply a
  exact Prod.ext rfl (Prod.ext (h p x.2.1) (h q x.2.2))

variable {E κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem mixed_cover_periodic_value (e : κ → Point 2)
    (β : List κ) (u : Cylinder3 p q → E)
    {x y : Point 2} (hxy : cover3 (p := p) (q := q) x = cover3 y) :
    mixed e β (u ∘ cover3) x = mixed e β (u ∘ cover3) y := by
  have hd : cover3 (p := p) (q := q) (x-y) = 0 := by rw [cover3_sub, hxy, sub_self]
  have he : Function.Periodic (u ∘ cover3) (x-y) := by
    intro z
    simp only [Function.comp_apply]
    have hz : cover3 (p := p) (q := q) (z + (x-y)) = cover3 z + cover3 (x-y) := by
      simp [cover3, AddCircle.coe_add]
    rw [hz, hd, add_zero]
  have h := congrFun ((Cusp.StripNorm.mixed_translate e β (u ∘ cover3) (x-y)).symm.trans
    (congrArg (mixed e β) (funext he))) y
  rwa [show y + (x-y) = x by abel] at h

/-- Descend a smooth lifted derivative to a measurable representative
on the cylinder. The derivative agrees at every lift, not just in the
chosen half-open period cell. -/
def cylinderJet (e : κ → Point 2) (α : List κ) (u : Cylinder3 p q → E)
    (y : Cylinder3 p q) : E :=
  mixed e α (u ∘ cover3) (cylinderSection y)

theorem measurable_cylinderJet [MeasurableSpace E] [BorelSpace E]
    (e : κ → Point 2) (α : List κ) (u : Cylinder3 p q → E)
    (h : ContDiff ℝ ∞ (u ∘ cover3)) : Measurable (cylinderJet e α u) :=
  (Cusp.Composition.smooth e α h).continuous.measurable.comp measurable_cylinderSection

theorem cylinderJet_cover3 (e : κ → Point 2) (α : List κ)
    (u : Cylinder3 p q → E) (x : Point 2) :
    cylinderJet e α u (cover3 x) = mixed e α (u ∘ cover3) x :=
  mixed_cover_periodic_value e α u (cover3_cylinderSection (cover3 x))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderJet_cover3
