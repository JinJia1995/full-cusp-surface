import FriedrichsCylinderRemainderValue

namespace Cusp.LocalConstruction
open Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- The actual cylindrical remainder has a common constant over all
slices with fixed compact state range and common bounds on the low jets. -/
theorem cylinder_remainder_pointwise_uniform
    (V : S → Cylinder3 p q → E) (hV : ∀ s, ContDiff ℝ ∞ (V s ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (K : Set E) (hK : IsCompact K) (hVK : ∀ s x, V s x ∈ K)
    (Λ : ℝ) (hlow : ∀ s (β : List (Fin 3)), β.length ≤ 3 →
      ∀ x, ‖cylinderJet ax β (V s) x‖ ≤ Λ)
    (j : Fin 3) (α : List (Fin 3)) (ha : α.length ≤ 6) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s x, ‖cylinderTransportRemainder j α A (V s) x‖ ≤
      C * ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β (V s) x‖ := by
  let δ := fun (k : S × Cylinder3 p q) => ∑ β ∈ positiveWords (Fin 3), ‖cylinderJet ax β (V k.1) k.2‖
  have hδ (k : S × Cylinder3 p q) : 0 ≤ δ k := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hjet (k : S × Cylinder3 p q) (β : List (Fin 3)) (hn : β ≠ []) (hβ : β.length ≤ 6) :
      ‖mixed ax β (V k.1 ∘ cover3) (cylinderSection k.2)‖ ≤ |δ k| := by
    rw [abs_of_nonneg (hδ k)]
    change ‖cylinderJet ax β (V k.1) k.2‖ ≤ δ k
    exact Finset.single_le_sum (f := fun a => ‖cylinderJet ax a (V k.1) k.2‖)
      (fun _ _ => norm_nonneg _) (mem_positiveWords.mpr ⟨hn,hβ⟩)
  obtain ⟨C,hC,h⟩ := pure_spatial_transport_remainder ax j
    (fun k : S × Cylinder3 p q => cylinderSection k.2) (fun k => V k.1 ∘ cover3) δ
    (fun k => (hV k.1).contDiffAt)
    (fun k β hb => hlow k.1 β hb k.2)
    hjet K hK
    (fun k => by simpa only [Function.comp_apply, cover3_cylinderSection] using hVK k.1 k.2)
    A (fun _ _ => hA.contDiffAt) α ha
  refine ⟨C,hC,fun s x => ?_⟩
  have hval := cylinderTransportRemainder_cover j α A (V s) (cylinderSection x)
  rw [cover3_cylinderSection] at hval
  rw [hval]
  simpa only [δ,abs_of_nonneg (hδ (s,x))] using h (s,x)

/-- Cylindrical tame bound with an arbitrary high order. -/
theorem cylinder_remainder_pointwise_tame
    (ℓ k : ℕ) (hk : 1 ≤ k) (hℓ : 1 ≤ ℓ) (hkl : k ≤ 2*ℓ)
    (V : S → Cylinder3 p q → E) (hV : ∀ s, ContDiff ℝ ∞ (V s ∘ cover3))
    (A : E → E →L[ℝ] E) (hA : ContDiff ℝ ∞ A)
    (K : Set E) (hK : IsCompact K) (hVK : ∀ s x, V s x ∈ K)
    (Λ : ℝ) (hlow : ∀ s (β : List (Fin 3)), β.length ≤ ℓ →
      ∀ x, ‖cylinderJet ax β (V s) x‖ ≤ Λ)
    (j : Fin 3) (α : List (Fin 3)) (ha : α.length ≤ k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s x, ‖cylinderTransportRemainder j α A (V s) x‖ ≤
      C * ∑ β ∈ ((StripNorm.words (Fin 3) k).filter fun β => β ≠ []), ‖cylinderJet ax β (V s) x‖ := by
  let δ := fun (s : S × Cylinder3 p q) => ∑ β ∈ ((StripNorm.words (Fin 3) k).filter fun β => β ≠ []), ‖cylinderJet ax β (V s.1) s.2‖
  have hδ (s : S × Cylinder3 p q) : 0 ≤ δ s := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hjet (s : S × Cylinder3 p q) (β : List (Fin 3)) (hn : β ≠ []) (hβ : β.length ≤ k) :
      ‖mixed ax β (V s.1 ∘ cover3) (cylinderSection s.2)‖ ≤ |δ s| := by
    rw [abs_of_nonneg (hδ s)]
    change ‖cylinderJet ax β (V s.1) s.2‖ ≤ δ s
    exact Finset.single_le_sum (f := fun a => ‖cylinderJet ax a (V s.1) s.2‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_filter.mpr ⟨StripNorm.mem_words.mpr hβ,hn⟩)
  obtain ⟨C,hC,h⟩ := pure_spatial_transport_remainder_tame ℓ k hk hℓ hkl ax j
    (fun s : S × Cylinder3 p q => cylinderSection s.2) (fun s => V s.1 ∘ cover3) δ
    (fun s => (hV s.1).contDiffAt)
    (fun s β hb => hlow s.1 β hb s.2)
    hjet K hK
    (fun s => by simpa only [Function.comp_apply, cover3_cylinderSection] using hVK s.1 s.2)
    A (fun _ _ => hA.contDiffAt) α ha
  refine ⟨C,hC,fun s x => ?_⟩
  have hval := cylinderTransportRemainder_cover j α A (V s) (cylinderSection x)
  rw [cover3_cylinderSection] at hval
  rw [hval]
  simpa only [δ,abs_of_nonneg (hδ (s,x))] using h (s,x)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_remainder_pointwise_uniform

#print axioms Cusp.LocalConstruction.cylinder_remainder_pointwise_tame
