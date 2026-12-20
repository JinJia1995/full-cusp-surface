import FriedrichsCylinderRemainderValue

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 20000
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- One commutator constant works across any family of slices whose
low jet size and state range are fixed. -/
theorem cylinder_transport_remainder_uniform_pointwise
    (V : S → Cylinder3 p q → E) (hV : ∀ s, ContDiff ℝ ∞ (V s ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (K : Set E) (hK : IsCompact K) (hVK : ∀ s x, V s x ∈ K)
    (Λ : ℝ) (hlow : ∀ s (β : List (Fin 3)), β.length ≤ 3 →
      ∀ x, ‖cylinderJet ax β (V s) x‖ ≤ Λ)
    (hLp : ∀ s β, β ∈ positiveWords (Fin 3) → MemLp (cylinderJet ax β (V s)) 2 volume)
    (j : Fin 3) (α : List (Fin 3)) (ha : α.length ≤ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      MemLp (cylinderTransportRemainder j α A (V s)) 2 volume ∧
      ∀ x, ‖cylinderTransportRemainder j α A (V s) x‖ ≤
        C * ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β (V s) x‖ := by
  let R := fun s => cylinderTransportRemainder j α A (V s)
  have hRm (s : S) : Measurable (R s) :=
    measurable_cylinderTransportRemainder j α A hA (V s) (hV s)
  have heq (s : S) (x : Cylinder3 p q) :
      R s x = remTerm ax α (A ∘ (V s ∘ cover3))
        (directional ax j (V s ∘ cover3)) (cylinderSection x) := by
    have h := cylinderTransportRemainder_cover j α A (V s) (cylinderSection x)
    rwa [cover3_cylinderSection] at h
  obtain ⟨C, hC, H⟩ := transport_remainder_memLp (S := S)
    (volume : Measure (Cylinder3 p q)) ax j cylinderSection
    (fun s => V s ∘ cover3) (Λ := Λ) (fun s _ => (hV s).contDiffAt)
    (fun s x β hβ => hlow s β hβ x)
    (fun s β => cylinderJet ax β (V s)) (fun _ _ _ _ => rfl) hLp
    K hK (fun s x => by simpa only [Function.comp_apply, cover3_cylinderSection] using hVK s x)
    A (fun _ _ => hA.contDiffAt) α ha
    (fun s => by rw [← funext (heq s)]; exact (hRm s).aestronglyMeasurable)
  refine ⟨C,hC,fun s => ⟨?_,?_⟩⟩
  · exact MemLp.ae_eq (Filter.Eventually.of_forall fun x => (heq s x).symm) (H s).1
  · intro x
    rw [show cylinderTransportRemainder j α A (V s) x = R s x from rfl, heq s x]
    exact (H s).2 x

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_transport_remainder_uniform_pointwise
