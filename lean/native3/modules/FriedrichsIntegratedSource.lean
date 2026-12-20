import FriedrichsApproximateGrowth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped NNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable {ι : Type} [Fintype ι]
variable (k : Point 2 → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
  (hs : tsupport k ⊆ kernelCell p q)
variable (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
variable (A : ι → E → E →L[ℝ] E)
variable (K L : ι → ℝ≥0) (hA : ∀ j, LipschitzWith (L j) (A j))
variable (hK : ∀ j x, ‖A j x‖ ≤ K j)
variable (D : ι → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
variable (b : ι → L2Cylinder p q E)

/-- On the original L² trajectory there is a single time-integrated source
whose outer smoothing gives the spatial increment. Its derivatives may
thus be recovered using the same source with differentiated kernels. -/
theorem approximateRhs_integrated_source
    {z : Set ℝ} (hz : IsOpen z) (hconv : Convex ℝ z) {s : ℝ} (h_s : s ∈ z)
    (U : ℝ → L2Cylinder p q E)
    (hU : ∀ t ∈ z,
      HasDerivAt U (approximateRhs k hk hc hs f hf A K L hA hK D b (U t)) t) :
    ∃ Q : ℝ → L2Cylinder p q E, Q s = 0 ∧
      ∀ t ∈ z,
        HasDerivAt Q (∑ a, approximateTerm k hk hc hs f hf A K L hA hK D b a (U t)) t ∧
        U t = U s - compactKernelCLM k hk hc hs (Q t) := by
  let G := fun u => ∑ a, approximateTerm k hk hc hs f hf A K L hA hK D b a u
  let J : L2Cylinder p q E →L[ℝ] L2Cylinder p q E := compactKernelCLM k hk hc hs
  have hG : Continuous G := continuous_finset_sum _ fun a _ =>
    approximateTerm_continuous k hk hc hs f hf A K L hA hK D b a
  have hUc : ContinuousOn U z :=
    fun t ht => (hU t ht).continuousAt.continuousWithinAt
  have hGU : ContinuousOn (G ∘ U) z := hG.comp_continuousOn hUc
  let Q : ℝ → L2Cylinder p q E := fun t => ∫ a in s..t, G (U a)
  have hQs : Q s = 0 := by simp [Q]
  have hQ : ∀ t ∈ z, HasDerivAt Q (G (U t)) t := by
    intro t ht
    have hint : IntervalIntegrable (G ∘ U) volume s t :=
      (hGU.mono ((convex_iff_ordConnected.mp hconv).uIcc_subset h_s ht)).intervalIntegrable
    exact intervalIntegral.integral_hasDerivAt_right hint (hGU.stronglyMeasurableAtFilter hz t ht)
      ((hGU t ht).continuousAt (hz.mem_nhds ht))
  have hV : ∀ t ∈ z, HasDerivAt (fun t => U s - J (Q t)) (-J (G (U t))) t := by
    intro t ht
    simpa only [zero_sub] using (hasDerivAt_const t (U s)).sub
      (J.hasFDerivAt.comp_hasDerivAt t (hQ t ht))
  have heq : EqOn U (fun t => U s - J (Q t)) z :=
    hz.eqOn_of_deriv_eq hconv.isPreconnected
      (fun t ht => (hU t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hV t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hU t ht).deriv.trans (hV t ht).deriv.symm)
      h_s (by simp [hQs])
  exact ⟨Q, hQs, fun t ht => ⟨hQ t ht, heq ht⟩⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.approximateRhs_integrated_source
