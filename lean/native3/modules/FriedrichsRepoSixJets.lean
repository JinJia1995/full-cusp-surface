import FriedrichsRepoActualJets
import FriedrichsRepoSourceLp

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped NNReal ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

variable (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
variable (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
variable (A : Fin 3 → E → E →L[ℝ] E)
variable (K L : Fin 3 → ℝ≥0) (hA : ∀ j, LipschitzWith (L j) (A j))
variable (hK : ∀ j x, ‖A j x‖ ≤ K j)
variable (b : Fin 3 → L2Cylinder p q E)
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))
local notation "k" => Cusp.Cartesian.kernel (n := 2) hr i

theorem repoApproximateRhs_six_jets [ProperSpace E]
    (hfₛ : ContDiff ℝ ∞ (f ∘ cover3)) (hAₛ : ∀ j, ContDiff ℝ ∞ (A j))
    (hb : ∀ a, (⇑(b a) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [a] f)
    (z : Set ℝ) (hz : IsOpen z) (hconv : Convex ℝ z) {s : ℝ} (hs : s ∈ z)
    (U : ℝ → L2Cylinder p q E)
    (hU : ∀ t ∈ z, HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (u₀ : Cylinder3 p q → E) (hu₀ : ContDiff ℝ ∞ (u₀ ∘ cover3))
    (h₀ : (⇑(U s) : Cylinder3 p q → E) =ᵐ[volume] u₀)
    (hJ₀ : ∀ α, α.length ≤ 6 → MemLp (cylinderJet ax α u₀) 2 volume)
    (hFL : ∀ β, β ≠ [] → β.length ≤ 7 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hFb : ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf) :
    ∃ Q : ℝ → L2Cylinder p q E, Q s = 0 ∧ ∀ t ∈ z,
      let u := fun x => u₀ x - coveredKernel k (Q t) x
      (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u ∧
      ∀ α (ha : α.length ≤ 6),
        let W := fun a => (hJ₀ α ha).toLp (cylinderJet ax α u₀) -
          repoMixedKernelCLM hr i hp hq α (Q a)
        ContDiff ℝ ∞ (u ∘ cover3) ∧
        (⇑(W t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax α u ∧
        HasDerivAt W (-repoKernelCLM hr i hp hq
          ((repoTransportSource_memLp_of_proper hr i hp hq f hfₛ hFL Bf hFb A hAₛ
            (fun j => (K j : ℝ)) hK (U t) α ha).toLp (cylinderJet ax α (repoTransportSource hr i f A (U t))))) t := by
  exact repoApproximateRhs_actual_jets hr i hp hq f hf A K L hA hK b hfₛ hAₛ hb
    z hz hconv hs U hU u₀ hu₀ h₀ 6 hJ₀ (fun t _ α ha =>
      repoTransportSource_memLp_of_proper hr i hp hq f hfₛ hFL Bf hFb A hAₛ
        (fun j => (K j : ℝ)) hK (U t) α ha)

/-- The actual trajectory has time-differentiable jets of every
order for which the original slice has finite energy. -/
theorem repoApproximateRhs_all_jets [ProperSpace E]
    (m : ℕ) (hm : 1 ≤ m)
    (hfₛ : ContDiff ℝ ∞ (f ∘ cover3)) (hAₛ : ∀ j, ContDiff ℝ ∞ (A j))
    (hb : ∀ a, (⇑(b a) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [a] f)
    (z : Set ℝ) (hz : IsOpen z) (hconv : Convex ℝ z) {s : ℝ} (hs : s ∈ z)
    (U : ℝ → L2Cylinder p q E)
    (hU : ∀ t ∈ z, HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (u₀ : Cylinder3 p q → E) (hu₀ : ContDiff ℝ ∞ (u₀ ∘ cover3))
    (h₀ : (⇑(U s) : Cylinder3 p q → E) =ᵐ[volume] u₀)
    (hJ₀ : ∀ α, α.length ≤ m → MemLp (cylinderJet ax α u₀) 2 volume)
    (hFL : ∀ β, β ≠ [] → β.length ≤ m+1 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hFb : ∀ β, β.length ≤ m → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf) :
    ∃ Q : ℝ → L2Cylinder p q E, Q s = 0 ∧ ∀ t ∈ z,
      let u := fun x => u₀ x - coveredKernel k (Q t) x
      (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u ∧
      ∀ α (ha : α.length ≤ m),
        let W := fun a => (hJ₀ α ha).toLp (cylinderJet ax α u₀) -
          repoMixedKernelCLM hr i hp hq α (Q a)
        ContDiff ℝ ∞ (u ∘ cover3) ∧
        (⇑(W t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax α u ∧
        HasDerivAt W (-repoKernelCLM hr i hp hq
          ((repoTransportSource_memLp_all_of_proper m hm hr i hp hq f hfₛ hFL Bf hFb A hAₛ
            (fun j => (K j : ℝ)) hK (U t) α ha).toLp (cylinderJet ax α (repoTransportSource hr i f A (U t))))) t := by
  exact repoApproximateRhs_actual_jets hr i hp hq f hf A K L hA hK b hfₛ hAₛ hb
    z hz hconv hs U hU u₀ hu₀ h₀ m hJ₀ (fun t _ α ha =>
      repoTransportSource_memLp_all_of_proper m hm hr i hp hq f hfₛ hFL Bf hFb A hAₛ
        (fun j => (K j : ℝ)) hK (U t) α ha)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoApproximateRhs_six_jets

#print axioms Cusp.LocalConstruction.repoApproximateRhs_all_jets
