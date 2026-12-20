import FriedrichsCylinderInterpolation
import FriedrichsCylinderSection

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff InnerProductSpace
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {κ : Type*}

omit [MeasurableSpace E] [BorelSpace E] in
theorem cylinderJet_append (e : κ → Point 2) (α β : List κ) (u : Cylinder3 p q → E) :
    cylinderJet e β (cylinderJet e α u) = cylinderJet e (α ++ β) u := by
  have he : cylinderJet e α u ∘ cover3 = mixed e α (u ∘ cover3) :=
    funext (cylinderJet_cover3 e α u)
  unfold cylinderJet
  change (fun x => mixed e β (cylinderJet e α u ∘ cover3) (cylinderSection x)) = _
  rw [he, Embedding.mixed_append]

omit [MeasurableSpace E] [BorelSpace E] in
theorem cylinderJet_sub (e : κ → Point 2) (α : List κ) {u v : Cylinder3 p q → E}
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (hv : ContDiff ℝ ∞ (v ∘ cover3)) :
    cylinderJet e α (u-v) = cylinderJet e α u - cylinderJet e α v := by
  ext x
  unfold cylinderJet
  change mixed e α ((u ∘ cover3)-(v ∘ cover3)) (cylinderSection x) = _
  rw [mixed_sub e α hu hv]
  rfl

omit [MeasurableSpace E] [BorelSpace E] in
theorem cylinderJet_hasDeriv (e : κ → Point 2) (α : List κ) (j : κ) (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) (z : Point 2) :
    HasDerivAt (fun s : ℝ => cylinderJet e α u (cover3 (z+s • e j)))
      (cylinderJet e (α ++ [j]) u (cover3 z)) 0 := by
  have ht : HasDerivAt (fun s : ℝ => z+s • e j) (e j) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (e j)).const_add z)
  have hs := Cusp.Composition.smooth e α hu
  have hh := ((hs.differentiable (by simp)) (z+(0 : ℝ) • e j)).hasFDerivAt.comp_hasDerivAt 0 ht
  simpa only [cylinderJet_cover3, Embedding.mixed_append, Chain.mixed_cons, zero_smul, add_zero] using hh

omit [MeasurableSpace E] [BorelSpace E] in
theorem cylinderJet_comp_cover_smooth (e : κ → Point 2) (α : List κ) (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3)) : ContDiff ℝ ∞ (cylinderJet e α u ∘ cover3) := by
  rw [show cylinderJet e α u ∘ cover3 = mixed e α (u ∘ cover3) from funext (cylinderJet_cover3 e α u)]
  exact Cusp.Composition.smooth e α hu

variable [SecondCountableTopology E]

theorem cylinderJet_interpolation (e : κ → Point 2) (α : List κ) (j : κ) (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (h₀ : MemLp (cylinderJet e α u) 2 volume)
    (h₁ : MemLp (cylinderJet e (α ++ [j]) u) 2 volume)
    (h₂ : MemLp (cylinderJet e ((α ++ [j]) ++ [j]) u) 2 volume) :
    ‖h₁.toLp _‖^2 ≤ ‖h₀.toLp _‖ * ‖h₂.toLp _‖ := by
  refine cylinder_directional_interpolation (e j) _ _ _ h₀ h₁ h₂ ?_ ?_
    (cylinderJet_hasDeriv e α j u hu) (cylinderJet_hasDeriv e (α ++ [j]) j u hu)
  · have h (β : List κ) := measurable_cylinderJet e β u hu
    exact (continuous_inner.measurable.comp ((h _).prodMk (h _))).add
      (continuous_inner.measurable.comp ((h _).prodMk (h _)))
  · intro z
    have h (β : List κ) : Continuous (fun t : ℝ => cylinderJet e β u (cover3 (z+t • e j))) :=
      (cylinderJet_comp_cover_smooth e β u hu).continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))
    exact ((h _).inner (h _)).add ((h _).inner (h _))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinderJet_interpolation
