import FriedrichsActualJetEvolution
import FriedrichsActualSourceValue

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

theorem repoApproximateRhs_actual_jets
    (hfₛ : ContDiff ℝ ∞ (f ∘ cover3)) (hAₛ : ∀ j, ContDiff ℝ ∞ (A j))
    (hb : ∀ a, (⇑(b a) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [a] f)
    (z : Set ℝ) (hz : IsOpen z) (hconv : Convex ℝ z) {s : ℝ} (hs : s ∈ z)
    (U : ℝ → L2Cylinder p q E)
    (hU : ∀ t ∈ z, HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (u₀ : Cylinder3 p q → E) (hu₀ : ContDiff ℝ ∞ (u₀ ∘ cover3))
    (h₀ : (⇑(U s) : Cylinder3 p q → E) =ᵐ[volume] u₀)
    (m : ℕ) (hJ₀ : ∀ α, α.length ≤ m → MemLp (cylinderJet ax α u₀) 2 volume)
    (hGJ : ∀ t ∈ z, ∀ α, α.length ≤ m →
      MemLp (cylinderJet ax α (repoTransportSource hr i f A (U t))) 2 volume) :
    ∃ Q : ℝ → L2Cylinder p q E, Q s = 0 ∧ ∀ t (ht : t ∈ z),
      let u := fun x => u₀ x - coveredKernel k (Q t) x
      (⇑(U t) : Cylinder3 p q → E) =ᵐ[volume] u ∧
      ∀ α (ha : α.length ≤ m),
        let W := fun a => (hJ₀ α ha).toLp (cylinderJet ax α u₀) -
          repoMixedKernelCLM hr i hp hq α (Q a)
        ContDiff ℝ ∞ (u ∘ cover3) ∧
        (⇑(W t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax α u ∧
        HasDerivAt W (-repoKernelCLM hr i hp hq
          ((hGJ t ht α ha).toLp (cylinderJet ax α (repoTransportSource hr i f A (U t))))) t := by
  have hk : ContDiff ℝ ∞ k := (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
  have hc : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  have hkS := repoKernel_tsupport_cell hr i hp hq
  obtain ⟨Q, hQs, hQ⟩ := approximateRhs_integrated_source k hk.continuous hc hkS
    f hf A K L hA hK (fun j => repoDerivativeCLM hr i hp hq (ax j)) b hz hconv hs U hU
  refine ⟨Q, hQs, fun t ht => ⟨?_, ?_⟩⟩
  · rw [(hQ t ht).2]
    filter_upwards [Lp.coeFn_sub (U s) (repoKernelCLM hr i hp hq (Q t)),
      h₀, compactKernel_ae k hk.continuous hc hkS (Q t)] with x hx hy hw
    exact hx.trans (by rw [Pi.sub_apply, hy]; exact congrArg (u₀ x - ·) hw)
  · intro α ha
    let G := repoTransportSource hr i f A (U t)
    have hnil : cylinderJet ax [] G = G := by
      funext x
      exact congrArg G (cover3_cylinderSection x)
    have hbase :
        (∑ a, repoApproximateTerm hr i hp hq f hf A K L hA hK b a (U t)) =
          (hGJ t ht [] (by simp)).toLp (cylinderJet ax [] G) := by
      apply Lp.ext
      have he := repoTransportSource_ae hr i hp hq f hf A K L hA hK b hfₛ hb (U t)
      change _ =ᵐ[volume] G at he
      have hmem := (hGJ t ht [] (by simp)).coeFn_toLp
      exact he.trans (Filter.EventuallyEq.symm (hmem.trans (Filter.Eventually.of_forall (congrFun hnil))))
    have hQt :
        HasDerivAt Q ((hGJ t ht [] (by simp)).toLp (cylinderJet ax [] G)) t := by
      rw [← hbase]
      exact (hQ t ht).1
    exact actual_jet_from_primitive k hk hc hkS u₀ hu₀ G
      (repoTransportSource_smooth hr i f A hfₛ hAₛ (U t))
      m (hGJ t ht) α ha (hJ₀ α ha) Q t hQt

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoApproximateRhs_actual_jets
