import FriedrichsCylinderSection
import Mathlib.MeasureTheory.Measure.OpenPos

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped ContDiff

variable {p q : ℝ}

theorem continuous_of_continuous_cylinder_lift {E : Type*} [TopologicalSpace E]
    (u : Cylinder3 p q → E) (h : Continuous (u ∘ cover3)) : Continuous u := by
  let F : ℝ × (ℝ × ℝ) → Cylinder3 p q := fun z => (z.1, (z.2.1 : AddCircle p), (z.2.2 : AddCircle q))
  have hF : IsOpenQuotientMap F :=
    IsOpenQuotientMap.id.prodMap
      (QuotientAddGroup.isOpenQuotientMap_mk.prodMap QuotientAddGroup.isOpenQuotientMap_mk)
  apply hF.continuous_comp_iff.mp
  let G : ℝ × (ℝ × ℝ) → Point 2 := fun z => ![z.1,z.2.1,z.2.2]
  have hG : Continuous G := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_snd.comp continuous_snd
  exact h.comp hG

variable [Fact (0 < p)] [Fact (0 < q)]

theorem eq_of_smooth_cylinder_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : Cylinder3 p q → E) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (hv : ContDiff ℝ ∞ (v ∘ cover3)) (he : u =ᵐ[volume] v) : u = v :=
  Measure.eq_of_ae_eq he (continuous_of_continuous_cylinder_lift u hu.continuous)
      (continuous_of_continuous_cylinder_lift v hv.continuous)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.eq_of_smooth_cylinder_ae
