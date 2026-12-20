import FriedrichsCylinderStateRecovery

namespace Cusp.LocalConstruction
open Set MeasureTheory Strip Cusp.Chain
open scoped ContDiff Topology
noncomputable section
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [CompleteSpace E]

theorem cylinder_full_low_jet_bound
    (T F : ℝ) (hT : 0 ≤ T) (hF : 0 ≤ F) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (u f : Cylinder3 p q → E),
      ContDiff ℝ ∞ (u ∘ cover3) → ContDiff ℝ ∞ (f ∘ cover3) →
      (∀ β : List (Fin 3), β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ F) →
      Integrable (trueSixDensity (fun x => u x - f x)) →
      (∫ x, trueSixDensity (fun y => u y - f y) x) ≤ T →
      ∀ β : List (Fin 3), β.length ≤ 3 → ∀ x, ‖cylinderJet ax β u x‖ ≤ G := by
  obtain ⟨C,hC,hEst⟩ := repo_physical_low_from_six (p := p) (q := q) (E := E)
  refine ⟨C * Real.sqrt T + F,add_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) hF,?_⟩
  intro u f hu hf hFb hI hBound β hβ x
  let w := fun y => u y - f y
  have hw : ContDiff ℝ ∞ (w ∘ cover3) := hu.sub hf
  have hLp (β : List (Fin 3)) (hb : β.length ≤ 6) := trueSix_memLp w hw hI β hb
  let J (β : List (Fin 3)) : L2Cylinder p q E :=
    if hb : β.length ≤ 6 then (hLp β hb).toLp (cylinderJet ax β w) else 0
  have hRep (β : List (Fin 3)) (hb : β.length ≤ 6) :
      (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β w := by
    simp only [J,dif_pos hb]
    exact (hLp β hb).coeFn_toLp
  have hsum : (∑ β ∈ StripNorm.words (Fin 3) 6, ‖J β‖^2) ≤ T :=
    ((trueSixDensity_of_rep J hRep).2).symm.trans_le hBound
  have hj (β : List (Fin 3)) (hb : β.length ≤ 6) : ‖J β‖^2 ≤ T :=
    (Finset.single_le_sum (f := fun β => ‖J β‖^2) (fun _ _ => sq_nonneg _)
      (StripNorm.mem_words.mpr hb)).trans hsum
  have he : cylinderJet ax β u x = cylinderJet ax β w x + cylinderJet ax β f x := by
    have hu' : (fun y => w y + f y) = u := by funext y; exact sub_add_cancel _ _
    rw [← hu']
    exact cylinderJet_add β w f hw hf x
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hEst w hw J T hT hRep hj β hβ x) (hFb β hβ x))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_full_low_jet_bound
