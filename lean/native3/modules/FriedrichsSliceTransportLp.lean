import FriedrichsUniformRemainderPointwise
import FriedrichsCylinderRemainderValue
import RegEquation

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

theorem cylinder_transport_term_memLp
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ ∞ (V ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (K : Set E) (hK : IsCompact K) (hVK : ∀ x, V x ∈ K)
    (B : ℝ) (hB : ∀ y, ‖A y‖ ≤ B)
    (Λ : ℝ) (hlow : ∀ β : List (Fin 3), β.length ≤ 3 →
      ∀ x, ‖cylinderJet ax β V x‖ ≤ Λ)
    (hLp : ∀ β : List (Fin 3), β ≠ [] → β.length ≤ 7 →
      MemLp (cylinderJet ax β V) 2 volume)
    (j : Fin 3) (α : List (Fin 3)) (ha : α.length ≤ 6) :
    MemLp (cylinderJet ax α (fun x => A (V x) (cylinderJet ax [j] V x))) 2 volume := by
  let R := cylinderTransportRemainder j α A V
  have hRm : Measurable R := measurable_cylinderTransportRemainder j α A hA V hV
  have heq (x : Cylinder3 p q) :
      R x = remTerm ax α (A ∘ (V ∘ cover3)) (directional ax j (V ∘ cover3)) (cylinderSection x) := by
    have h := cylinderTransportRemainder_cover j α A V (cylinderSection x)
    rwa [cover3_cylinderSection] at h
  obtain ⟨_, _, H⟩ := transport_remainder_memLp (S := Unit) volume ax j cylinderSection
    (fun _ => V ∘ cover3) (Λ := Λ) (fun _ _ => hV.contDiffAt)
    (fun _ x β hβ => hlow β hβ x)
    (fun _ β => cylinderJet ax β V) (fun _ _ _ _ => rfl)
    (fun _ β hb => hLp β (mem_positiveWords.mp hb).1 ((mem_positiveWords.mp hb).2.trans (by decide)))
    K hK (fun _ x => by simpa only [Function.comp_apply, cover3_cylinderSection] using hVK x)
    A (fun _ _ => hA.contDiffAt) α ha
    (fun _ => by rw [← funext heq]; exact hRm.aestronglyMeasurable)
  have HR : MemLp R 2 volume := MemLp.ae_eq (Filter.Eventually.of_forall fun x => (heq x).symm) (H ()).1
  have hP : MemLp (fun x => A (V x) (cylinderJet ax (j::α) V x)) 2 volume := by
    have hVm : Measurable V := by
      simpa only [Function.comp_def, cover3_cylinderSection] using
        hV.continuous.measurable.comp (measurable_cylinderSection (p := p) (q := q))
    have heval : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hp := heval.measurable.comp ((hA.continuous.measurable.comp hVm).prodMk
      (measurable_cylinderJet ax (j::α) _ hV))
    refine (hLp (j::α) (by simp) (by simpa using Nat.succ_le_succ ha)).of_le_mul (c := B)
      hp.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => ((A (V x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  apply MemLp.ae_eq _ (HR.add hP)
  exact Filter.Eventually.of_forall fun x => sub_add_cancel _ _

/-- All L² source jets, with only positive jets of the state used. -/
theorem cylinder_transport_term_memLp_tame
    (ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkl : k ≤ 2*ℓ)
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ ∞ (V ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (K : Set E) (hK : IsCompact K) (hVK : ∀ x, V x ∈ K)
    (B : ℝ) (hB : ∀ y, ‖A y‖ ≤ B)
    (Λ : ℝ) (hlow : ∀ β : List (Fin 3), β.length ≤ ℓ →
      ∀ x, ‖cylinderJet ax β V x‖ ≤ Λ)
    (hLp : ∀ β : List (Fin 3), β ≠ [] → β.length ≤ k+1 →
      MemLp (cylinderJet ax β V) 2 volume)
    (j : Fin 3) (α : List (Fin 3)) (ha : α.length ≤ k) :
    MemLp (cylinderJet ax α (fun x => A (V x) (cylinderJet ax [j] V x))) 2 volume := by
  let R := cylinderTransportRemainder j α A V
  have hRm : Measurable R := measurable_cylinderTransportRemainder j α A hA V hV
  obtain ⟨C,_,hc⟩ := cylinder_remainder_pointwise_tame ℓ k hk hℓ hkl
    (S := Unit) (fun _ => V) (fun _ => hV) A hA K hK (fun _ => hVK) Λ
    (fun _ => hlow) j α ha
  let W := (StripNorm.words (Fin 3) k).filter fun β => β ≠ []
  have hsum : MemLp (fun x => ∑ β ∈ W, ‖cylinderJet ax β V x‖) 2 volume := by
    rw [show (fun x => ∑ β ∈ W, ‖cylinderJet ax β V x‖) =
        ∑ β ∈ W, (fun x => ‖cylinderJet ax β V x‖) by funext x; simp only [Finset.sum_apply]]
    exact memLp_finset_sum' (p := 2) (μ := volume) W
      (fun β hβ => ((hLp β (Finset.mem_filter.mp hβ).2)
        (Nat.le_succ_of_le (StripNorm.mem_words.mp (Finset.mem_filter.mp hβ).1))).norm)
  have HR : MemLp R 2 volume := hsum.of_le_mul (c := C) hRm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
      exact hc () x)
  have hP : MemLp (fun x => A (V x) (cylinderJet ax (j::α) V x)) 2 volume := by
    have hVm : Measurable V := by
      simpa only [Function.comp_def, cover3_cylinderSection] using
        hV.continuous.measurable.comp (measurable_cylinderSection (p := p) (q := q))
    have heval : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) :=
      continuous_fst.clm_apply continuous_snd
    have hp := heval.measurable.comp ((hA.continuous.measurable.comp hVm).prodMk
      (measurable_cylinderJet ax (j::α) _ hV))
    refine (hLp (j::α) (by simp) (by simpa using Nat.succ_le_succ ha)).of_le_mul (c := B)
      hp.aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => ((A (V x)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
  apply MemLp.ae_eq _ (HR.add hP)
  exact Filter.Eventually.of_forall fun x => sub_add_cancel _ _

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_transport_term_memLp

#print axioms Cusp.LocalConstruction.cylinder_transport_term_memLp_tame
