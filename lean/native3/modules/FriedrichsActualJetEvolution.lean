import FriedrichsKernelJetIdentity
import FriedrichsIntegratedSource
import FaadiBruno

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Recover both the pointwise spatial jets and the L² time evolution
from the same primitive. Only the source, not the initial perturbation,
is passed through the mollifier. -/
theorem actual_jet_from_primitive
    (k : Point 2 → ℝ) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    (hs : tsupport k ⊆ kernelCell p q)
    (u₀ : Cylinder3 p q → E) (hu₀ : ContDiff ℝ ∞ (u₀ ∘ cover3))
    (g : Cylinder3 p q → E) (hg : ContDiff ℝ ∞ (g ∘ cover3))
    (m : ℕ) (hgJ : ∀ β, β.length ≤ m → MemLp (cylinderJet ax β g) 2 volume)
    (α : List (Fin 3)) (hα : α.length ≤ m)
    (hj₀ : MemLp (cylinderJet ax α u₀) 2 volume)
    (Q : ℝ → L2Cylinder p q E) (t : ℝ)
    (hQ : HasDerivAt Q ((hgJ [] (by simp)).toLp (cylinderJet ax [] g)) t) :
    let W := fun a => hj₀.toLp (cylinderJet ax α u₀) - mixedKernelCLM k hk hc hs α (Q a)
    let u := fun x => u₀ x - coveredKernel k (Q t) x
    ContDiff ℝ ∞ (u ∘ cover3) ∧
    (⇑(W t) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax α u ∧
    HasDerivAt W (-compactKernelCLM k hk.continuous hc hs
      ((hgJ α hα).toLp (cylinderJet ax α g))) t := by
  dsimp only
  have hUs := coveredKernel_contDiff hc hk (Lp.memLp (Q t))
  refine ⟨hu₀.sub hUs, ?_, ?_⟩
  · have hj (y : Cylinder3 p q) :
        cylinderJet ax α (fun x => u₀ x - coveredKernel k (Q t) x) y =
          cylinderJet ax α u₀ y - coveredKernel (mixed ax α k) (Q t) y := by
      obtain ⟨z,rfl⟩ : ∃ z, cover3 z = y := ⟨cylinderSection y, cover3_cylinderSection y⟩
      simp only [cylinderJet_cover3]
      change mixed ax α ((u₀ ∘ cover3) - (coveredKernel k (Q t) ∘ cover3)) z = _
      rw [Cusp.Chain.mixed_sub _ _ hu₀ hUs, coveredKernel_mixed k hk hc _ (Lp.memLp _) _]
      rfl
    filter_upwards [Lp.coeFn_sub (hj₀.toLp (cylinderJet ax α u₀))
      (mixedKernelCLM k hk hc hs α (Q t)), hj₀.coeFn_toLp,
      mixedKernelCLM_ae k hk hc hs α (Q t)] with y hsub hleft hright
    exact hsub.trans (by rw [Pi.sub_apply, hleft, hright, hj])
  · rw [← mixedKernelCLM_on_smooth_jet k hk hc hs g hg m hgJ α hα]
    simpa only [zero_sub] using
      (hasDerivAt_const t (hj₀.toLp (cylinderJet ax α u₀))).sub
        ((mixedKernelCLM k hk hc hs α).hasFDerivAt.comp_hasDerivAt t hQ)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.actual_jet_from_primitive
