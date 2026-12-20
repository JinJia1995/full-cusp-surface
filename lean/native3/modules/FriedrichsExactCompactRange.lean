import FriedrichsPhysicalLow
import FriedrichsCylinderLimitC1

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinder_uniform_range_from_six
    (T F : ℝ) (hT : 0 ≤ T) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f u : Cylinder3 p q → E), (∀ x, ‖f x‖ ≤ F) →
      ContDiff ℝ ∞ (u ∘ cover3) →
      ∀ J : List (Fin 3) → L2Cylinder p q E,
      (∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u) →
      (∑ β ∈ StripNorm.words (Fin 3) 6, ‖J β‖^2) ≤ T →
      ∀ x, f x + u x ∈ Metric.closedBall (0:E) M := by
  obtain ⟨C,hC,hLow⟩ := repo_physical_low_from_six (p := p) (q := q) (E := E)
  refine ⟨max F 0 + C * Real.sqrt T,add_nonneg (le_max_right _ _) (mul_nonneg hC (Real.sqrt_nonneg _)),?_⟩
  intro f u hf hu J hJ hSum x
  have hJb (β : List (Fin 3)) (hb : β.length ≤ 6) : ‖J β‖^2 ≤ T :=
    (Finset.single_le_sum (f := fun β => ‖J β‖^2) (fun _ _ => sq_nonneg _)
      (StripNorm.mem_words.mpr hb)).trans hSum
  have h := hLow u hu J T hT hJ hJb [] (by simp) x
  have he : cylinderJet ax [] u x = u x := congrArg u (cover3_cylinderSection x)
  rw [he] at h
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_add_le _ _).trans (add_le_add ((hf x).trans (le_max_left _ _)) h)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_uniform_range_from_six
