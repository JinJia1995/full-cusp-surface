import FriedrichsPrincipalIntegral
import FriedrichsActualCommutator

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped InnerProductSpace
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem cover3_add (x z : Point 2) : cover3 (p := p) (q := q) (x+z) = cover3 x + cover3 z := by
  simp [cover3, AddCircle.coe_add]

theorem cylinder_principal_pair_integral_bound (v : Point 2)
    (W W' : Cylinder3 p q → E) (C C' : Cylinder3 p q → E →L[ℝ] E)
    (hW : ∀ z : Point 2, HasDerivAt (fun s : ℝ => W (cover3 (z+s • v))) (W' (cover3 z)) 0)
    (hC : ∀ z : Point 2, HasDerivAt (fun s : ℝ => C (cover3 (z+s • v))) (C' (cover3 z)) 0)
    (hSym : ∀ x u w, ⟪C x u, w⟫_ℝ = ⟪u, C x w⟫_ℝ)
    (hf : Integrable (fun x => ⟪W x, C x (W x)⟫_ℝ))
    (h₁ : Integrable (fun x => ⟪W x, C x (W' x)⟫_ℝ))
    (h₂ : Integrable (fun x => ⟪W x, C' x (W x)⟫_ℝ))
    (hgM : Measurable (fun x => 2 * ⟪W x, C x (W' x)⟫_ℝ + ⟪W x, C' x (W x)⟫_ℝ))
    (hc : ∀ z : Point 2, Continuous (fun t : ℝ =>
      2 * ⟪W (cover3 (z+t • v)), C (cover3 (z+t • v)) (W' (cover3 (z+t • v)))⟫_ℝ +
        ⟪W (cover3 (z+t • v)), C' (cover3 (z+t • v)) (W (cover3 (z+t • v)))⟫_ℝ))
    {D : ℝ} (hD : ∀ᵐ x ∂volume, ‖C' x‖ ≤ D)
    (hu : Integrable (fun x => ‖W x‖ ^ 2)) :
    |∫ x, ⟪W x, C x (W' x)⟫_ℝ| ≤ D / 2 * ∫ x, ‖W x‖ ^ 2 := by
  let T : ℝ → Cylinder3 p q ≃ᵐ Cylinder3 p q := fun t =>
    MeasurableEquiv.addRight (cover3 (t • v))
  have hs (t : ℝ) : MeasurePreserving (T t) volume volume :=
    cylinder3_translation (cover3 (t • v))
  have hm : Measurable (fun p : Cylinder3 p q × ℝ => T p.2 p.1) :=
    measurable_fst.add (measurable_cover3.comp (measurable_snd.smul_const v))
  have ht (z : Point 2) (t : ℝ) : T t (cover3 z) = cover3 (z+t • v) := (cover3_add _ _).symm
  refine principal_pair_integral_bound T hs hm W W' C C' ?_ ?_ hSym hf h₁ h₂ hgM ?_ hD hu
  · intro x t
    obtain ⟨z,rfl⟩ := cover3_surjective x
    simp only [ht]
    have hin : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
    have hbase := hW (z+t • v)
    have h := HasDerivAt.scomp_of_eq t hbase hin (by simp)
    simp only [sub_self, zero_smul, add_zero, one_smul, Function.comp_apply] at h
    convert h using 1
    funext s
    congr 2
    rw [sub_smul]
    abel
  · intro x t
    obtain ⟨z,rfl⟩ := cover3_surjective x
    simp only [ht]
    have hin : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
    have hbase := hC (z+t • v)
    have h := HasDerivAt.scomp_of_eq t hbase hin (by simp)
    simp only [sub_self, zero_smul, add_zero, one_smul, Function.comp_apply] at h
    convert h using 1
    funext s
    congr 2
    rw [sub_smul]
    abel
  · intro x
    obtain ⟨z,rfl⟩ := cover3_surjective x
    simpa only [ht] using hc z

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_principal_pair_integral_bound
