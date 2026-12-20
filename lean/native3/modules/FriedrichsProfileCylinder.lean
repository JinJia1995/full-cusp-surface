import FriedrichsCompactDataJets

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip
open scoped ContDiff
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The stationary ends assumed by the cusp theorem give precisely
the quotient-cylinder profile bounds used in the local solver. -/
theorem stationary_profile_cylinder
    (f : ℝ → E) (hf : ContDiff ℝ ∞ f)
    (hFlat : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y) :
    let F := fun x : Cylinder3 p q => f x.1
    ContDiff ℝ ∞ (F ∘ cover3) ∧
    (∀ β, β ≠ [] → MemLp (cylinderJet ax β F) 2 volume) ∧
    (∀ n : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ β, β.length ≤ n → ∀ x, ‖cylinderJet ax β F x‖ ≤ C) := by
  let F := fun x : Cylinder3 p q => f x.1
  have hF : ContDiff ℝ ∞ (F ∘ cover3) := hf.comp (contDiff_apply ℝ ℝ 0)
  obtain ⟨r,hr⟩ := hFlat
  have hR (x : Cylinder3 p q) (hx : r < x.1) : F x = f r := hr x.1 r (Or.inl ⟨hx.le,le_rfl⟩)
  have hL (x : Cylinder3 p q) (hx : x.1 < -r) : F x = f (-r) := hr x.1 (-r) (Or.inr ⟨hx.le,le_rfl⟩)
  exact ⟨hF,fun β => stationary_cylinder_jet_memLp F hF r _ _ hR hL β,
    stationary_cylinder_low_bounded F hF r _ _ hR hL⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.stationary_profile_cylinder
