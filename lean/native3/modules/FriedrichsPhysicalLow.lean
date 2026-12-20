import FriedrichsRepoActualLow

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff InnerProductSpace ENNReal
noncomputable section
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- Low pointwise jets of the unsmoothed physical representative are
controlled by its actual six L² jets. -/
theorem repo_physical_low_from_six :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u : Cylinder3 p q → E), ContDiff ℝ ∞ (u ∘ cover3) →
      ∀ (J : List (Fin 3) → L2Cylinder p q E) (T : ℝ), 0 ≤ T →
      (∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u) →
      (∀ β, β.length ≤ 6 → ‖J β‖^2 ≤ T) →
      ∀ (β : List (Fin 3)), β.length ≤ 3 → ∀ x, ‖cylinderJet ax β u x‖ ≤ C * Real.sqrt T := by
  obtain ⟨C,hC,hLow⟩ := cylinder_low_from_six (p := p) (q := q) (E := E)
  refine ⟨C,hC,?_⟩
  intro u hu J T hT hJ hN β hβ x
  have hI α hα : MemLp (cylinderJet ax α u) 2 volume :=
    MemLp.ae_eq (hJ α hα) (Lp.memLp (J α))
  have hQ (α : List (Fin 3)) (hα : α.length ≤ 6) : (∫ x, ‖cylinderJet ax α u x‖^2) ≤ T := by
    have he : (∫ x, ‖cylinderJet ax α u x‖^2) = ‖J α‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hJ α hα] with x hx
      rw [hx,real_inner_self_eq_norm_sq]
    exact he.trans_le (hN α hα)
  exact hLow (u ∘ cover3) hu (fun β => cylinderJet ax β u) T hT hI
    (fun α _ y => (cylinderJet_cover3 ax α u y).symm) hQ (cylinderSection x) β hβ

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_physical_low_from_six
