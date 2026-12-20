import FriedrichsWholeCylinderInterpolation
import FriedrichsLift

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped InnerProductSpace

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [Fact (0 < p)] [Fact (0 < q)] in
private theorem cover_surj : Function.Surjective (cover3 (p := p) (q := q)) := by
  rintro ⟨x, y, z⟩
  induction y using Quotient.inductionOn with
  | _ y =>
    induction z using Quotient.inductionOn with
    | _ z =>
      refine ⟨Fin.cons x (Fin.cons y (fun _ => z)), ?_⟩
      simp [cover3]; rfl

/-- Log-convexity of the three consecutive directional jet norms
on the full periodic cylinder, including its unbounded direction. -/
theorem cylinder_directional_interpolation (d : Point 2)
    (u v w : Cylinder3 p q → E)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hw : MemLp w 2 volume)
    (hm : Measurable (fun x => ⟪v x, v x⟫_ℝ + ⟪u x, w x⟫_ℝ))
    (hc : ∀ z : Point 2, Continuous (fun t : ℝ =>
      ⟪v (cover3 (z+t • d)), v (cover3 (z+t • d))⟫_ℝ +
      ⟪u (cover3 (z+t • d)), w (cover3 (z+t • d))⟫_ℝ))
    (hd₁ : ∀ z : Point 2, HasDerivAt (fun s : ℝ => u (cover3 (z+s • d))) (v (cover3 z)) 0)
    (hd₂ : ∀ z : Point 2, HasDerivAt (fun s : ℝ => v (cover3 (z+s • d))) (w (cover3 z)) 0) :
    ‖hv.toLp v‖ ^ 2 ≤ ‖hu.toLp u‖ * ‖hw.toLp w‖ := by
  let T : ℝ → Cylinder3 p q ≃ᵐ Cylinder3 p q := fun t =>
    MeasurableEquiv.addRight (cover3 (t • d))
  have hs (t : ℝ) : MeasurePreserving (T t) volume volume :=
    cylinder3_translation (cover3 (t • d))
  have hTm : Measurable (fun p : Cylinder3 p q × ℝ => T p.2 p.1) :=
    measurable_fst.add (measurable_cover3.comp (measurable_snd.smul_const d))
  have ht (z : Point 2) (t : ℝ) : T t (cover3 z) = cover3 (z+t • d) :=
    by simp [T, cover3, AddCircle.coe_add]
  have slide (a b : Cylinder3 p q → E)
      (hab : ∀ z : Point 2, HasDerivAt (fun s : ℝ => a (cover3 (z+s • d))) (b (cover3 z)) 0)
      (x : Cylinder3 p q) (t : ℝ) :
      HasDerivAt (fun s => a (T s x)) (b (T t x)) t := by
    obtain ⟨z,rfl⟩ := cover_surj x
    simp only [ht]
    have hin : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id' t).sub_const t
    have h := HasDerivAt.scomp_of_eq t (hab (z+t • d)) hin (by simp)
    simp only [sub_self, zero_smul, add_zero, one_smul, Function.comp_apply] at h
    convert h using 1
    funext s
    congr 2
    rw [sub_smul]
    abel
  refine directional_interpolation T hs hTm u v w hu hv hw hm ?_ (slide u v hd₁) (slide v w hd₂)
  intro x
  obtain ⟨z,rfl⟩ := cover_surj x
  simpa only [ht] using hc z

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_directional_interpolation
