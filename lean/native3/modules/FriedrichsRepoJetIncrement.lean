import FriedrichsIntegratedSource
import FriedrichsKernelJets
import FriedrichsRepoODE

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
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

abbrev repoMixedKernelCLM (α : List (Fin 3)) :
    L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  mixedKernelCLM (Cusp.Cartesian.kernel hr i)
    (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq) α

abbrev repoApproximateTerm (a : Fin 3) (u : L2Cylinder p q E) :
    L2Cylinder p q E :=
  approximateTerm (Cusp.Cartesian.kernel hr i)
    ((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).continuous
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq) f hf A K L hA hK
    (fun j => repoDerivativeCLM hr i hp hq (Pi.single j 1)) b a u

/-- On a fixed-radius solution, every spatial derivative of the increment
has an actual bounded L² kernel representative and an L² time derivative.
The initial perturbation itself is not regularized. -/
theorem repoApproximateRhs_jet_increment
    {z : Set ℝ} (hz : IsOpen z) (hconv : Convex ℝ z) {s : ℝ} (h_s : s ∈ z)
    (U : ℝ → L2Cylinder p q E)
    (hU : ∀ t ∈ z, HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t) :
    ∃ Q : ℝ → L2Cylinder p q E, Q s = 0 ∧
      ∀ t ∈ z,
        U t = U s - repoKernelCLM hr i hp hq (Q t) ∧
        (∀ α : List (Fin 3),
          HasDerivAt (fun a => repoMixedKernelCLM hr i hp hq α (Q a))
            (repoMixedKernelCLM hr i hp hq α
              (∑ a, repoApproximateTerm hr i hp hq f hf A K L hA hK b a (U t))) t ∧
          (⇑(repoMixedKernelCLM hr i hp hq α (Q t)) : Cylinder3 p q → E)
            =ᵐ[volume] coveredKernel
              (Chain.mixed (fun j : Fin 3 => (Pi.single j 1 : Point 2)) α
                (Cusp.Cartesian.kernel hr i)) (Q t) ∧
          Chain.mixed (fun j : Fin 3 => (Pi.single j 1 : Point 2)) α
            (coveredKernel (Cusp.Cartesian.kernel hr i) (Q t) ∘ cover3) =
            coveredKernel
              (Chain.mixed (fun j : Fin 3 => (Pi.single j 1 : Point 2)) α
                (Cusp.Cartesian.kernel hr i)) (Q t) ∘ cover3) := by
  obtain ⟨Q, hQ₀, hQ⟩ := approximateRhs_integrated_source (Cusp.Cartesian.kernel hr i)
    ((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).continuous
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq) f hf A K L hA hK
    (fun j => repoDerivativeCLM hr i hp hq (Pi.single j 1)) b hz hconv h_s U hU
  refine ⟨Q, hQ₀, fun t ht => ⟨(hQ t ht).2, fun α => ?_⟩⟩
  refine ⟨?_, mixedKernelCLM_ae _ _ _ _ _ _, ?_⟩
  · let J : L2Cylinder p q E →L[ℝ] L2Cylinder p q E := repoMixedKernelCLM hr i hp hq α
    have h := J.hasFDerivAt.comp_hasDerivAt t (hQ t ht).1
    exact h
  · exact coveredKernel_mixed _ (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed _ (Lp.memLp _) _

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoApproximateRhs_jet_increment
