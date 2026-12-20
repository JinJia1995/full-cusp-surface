import FriedrichsPureSpatialRemainder
import StripNorm

namespace Cusp.LocalConstruction
open MeasureTheory Cusp.Chain Cusp.Reg Cusp Set
open scoped ENNReal ContDiff
noncomputable section

variable {S X D E κ : Type*} [MeasurableSpace X]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq κ] [Fintype κ]

def positiveWords (κ : Type*) [DecidableEq κ] [Fintype κ] : Finset (List κ) :=
  (StripNorm.words κ 6).erase []

theorem mem_positiveWords {β : List κ} :
    β ∈ positiveWords κ ↔ β ≠ [] ∧ β.length ≤ 6 := by
  simp only [positiveWords, Finset.mem_erase, StripNorm.mem_words]

/-- Integrate the pointwise commutator bound using only positive jets.
The state and the frozen comparison do not have to belong to L². -/
theorem transport_remainder_memLp
    (μ : Measure X) (e : κ → D) (j : κ) (x : X → D) (V : S → D → E)
    {Λ : ℝ} (hV : ∀ (s : S) (y : X), ContDiffAt ℝ ∞ (V s) (x y))
    (hlow : ∀ s y (β : List κ), β.length ≤ 3 → ‖mixed e β (V s) (x y)‖ ≤ Λ)
    (J : S → List κ → X → E)
    (hJ : ∀ s β, β ∈ positiveWords κ → ∀ y, J s β y = mixed e β (V s) (x y))
    (hJL : ∀ s β, β ∈ positiveWords κ → MemLp (J s β) 2 μ)
    (K : Set E) (hK : IsCompact K) (hrange : ∀ s y, V s (x y) ∈ K)
    (A : E → E →L[ℝ] E) (hA : ∀ a ∈ K, ContDiffAt ℝ ∞ A a)
    (α : List κ) (hα : α.length ≤ 6)
    (hRm : ∀ s, AEStronglyMeasurable
      (fun y => remTerm e α (A ∘ V s) (directional e j (V s)) (x y)) μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      MemLp (fun y => remTerm e α (A ∘ V s) (directional e j (V s)) (x y)) 2 μ ∧
      ∀ y, ‖remTerm e α (A ∘ V s) (directional e j (V s)) (x y)‖ ≤
        C * ∑ β ∈ positiveWords κ, ‖J s β y‖ := by
  let δ := fun (p : S × X) => ∑ β ∈ positiveWords κ, ‖J p.1 β p.2‖
  have hδ (p : S × X) : 0 ≤ δ p :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hjets (p : S × X) (β : List κ) (hn : β ≠ []) (hβ : β.length ≤ 6) :
      ‖mixed e β (V p.1) (x p.2)‖ ≤ |δ p| := by
    have hb := mem_positiveWords.mpr ⟨hn,hβ⟩
    rw [abs_of_nonneg (hδ p), ← hJ p.1 β hb p.2]
    exact Finset.single_le_sum (f := fun a => ‖J p.1 a p.2‖)
      (fun _ _ => norm_nonneg _) hb
  obtain ⟨C,hC,h⟩ := pure_spatial_transport_remainder e j (fun p : S × X => x p.2)
    (fun p => V p.1) δ (fun p => hV p.1 p.2) (fun p => hlow p.1 p.2) hjets K hK
    (fun p => hrange p.1 p.2) A hA α hα
  refine ⟨C,hC,fun s => ⟨?_,fun y => ?_⟩⟩
  · have hδL : MemLp (fun y => δ (s,y)) 2 μ := by
      have he : (fun y => δ (s,y)) = ∑ β ∈ positiveWords κ, fun y => ‖J s β y‖ := by
        funext y
        simp [δ, Finset.sum_apply]
      rw [he]
      exact
      memLp_finset_sum' _ (fun β hb => (hJL s β hb).norm)
    apply hδL.of_le_mul (hRm s)
    exact Filter.Eventually.of_forall fun y => by
      simpa only [Real.norm_eq_abs] using h (s,y)
  · simpa only [abs_of_nonneg (hδ (s,y)), δ] using h (s,y)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.transport_remainder_memLp
