import FriedrichsJetInterpolation
import FriedrichsPhysicalLow

/-! Recover pointwise high derivative bounds from the already
formalized six-jet Sobolev inequality, applied to a differentiated
state. The reserve of six derivatives is harmless here. -/
set_option autoImplicit false
noncomputable section
namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff Topology
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem cylinder_high_sup :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Cylinder3 p q → E), ContDiff ℝ ∞ (u ∘ cover3) →
      ∀ (m : ℕ) (J : List (Fin 3) → L2Cylinder p q E) (A : ℝ), 0 ≤ A →
      (∀ β, β.length ≤ m+6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u) →
      (∀ β, β.length ≤ m+6 → ‖J β‖ ≤ A) →
      ∀ β : List (Fin 3), β.length ≤ m → ∀ x, ‖cylinderJet ax β u x‖ ≤ C*A := by
  obtain ⟨C,hC,hLow⟩ := repo_physical_low_from_six (p := p) (q := q) (E := E)
  refine ⟨C,hC,?_⟩
  intro u hu m J A hA hRep hBound β hβ x
  let w := cylinderJet ax β u
  let K (α : List (Fin 3)) := J (β++α)
  have hw := cylinderJet_comp_cover_smooth ax β u hu
  have hk (α : List (Fin 3)) (ha : α.length ≤ 6) :
      (⇑(K α) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax α w := by
    have hb := hRep (β++α) (by simp; omega)
    rw [← cylinderJet_append] at hb
    exact hb
  have hN (α : List (Fin 3)) (ha : α.length ≤ 6) : ‖K α‖^2 ≤ A^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hBound (β++α) (by simp; omega)) 2
  have h := hLow w hw K (A^2) (sq_nonneg _) hk hN [] (by simp) x
  rw [Real.sqrt_sq hA] at h
  have he : cylinderJet ax [] w x = w x := congrArg w (cover3_cylinderSection x)
  rw [he] at h
  exact h

end Cusp.LocalConstruction
end
#print axioms Cusp.LocalConstruction.cylinder_high_sup
