import FriedrichsCylinderFluxIntegral
import FriedrichsCylinderLimitC1

namespace Cusp.LocalConstruction
open MeasureTheory Strip

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]

/-- Integrating a compactly supported flux derivative over the entire
cylinder uses translation invariance, including in the two periodic directions. -/
theorem cylinder_flux_derivative_integral_zero
    (v : Point 2) (F G : Cylinder3 p q → ℝ)
    (hFi : Integrable F) (hGi : Integrable G) (hG : Continuous G)
    (hd : ∀ z : Point 2,
      HasDerivAt (fun s : ℝ => F (cover3 (z+s • v))) (G (cover3 z)) 0) :
    (∫ x, G x) = 0 := by
  let T : ℝ → Cylinder3 p q ≃ᵐ Cylinder3 p q := fun t =>
    MeasurableEquiv.addRight (cover3 (t • v))
  have hs (t : ℝ) : MeasurePreserving (T t) volume volume :=
    cylinder3_translation (cover3 (t • v))
  have hm : Measurable (fun p : Cylinder3 p q × ℝ => T p.2 p.1) :=
    measurable_fst.add (measurable_cover3.comp (measurable_snd.smul_const v))
  have ht (z : Point 2) (t : ℝ) : T t (cover3 z) = cover3 (z+t • v) :=
    (cover3_add _ _).symm
  refine integral_directional_eq_zero T hs hm F G hFi hGi hG.measurable ?_ ?_
  · intro x
    obtain ⟨z,rfl⟩ := cover3_surjective x
    simp only [ht]
    exact hG.comp (continuous_cover3.comp (continuous_const.add (continuous_id.smul continuous_const)))
  · intro x t
    obtain ⟨z,rfl⟩ := cover3_surjective x
    simp only [ht]
    have hin : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
    have h := HasDerivAt.scomp_of_eq t (hd (z+t • v)) hin (by simp)
    simp only [sub_self, zero_smul, add_zero, one_smul, Function.comp_apply] at h
    convert h using 1
    funext s
    congr 2
    rw [sub_smul]
    abel

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_flux_derivative_integral_zero
