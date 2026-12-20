import FriedrichsApproximateRhs

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped NNReal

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

omit [CompleteSpace E] [Fintype ι] in
theorem approximateTerm_continuous (j : ι) :
    Continuous (approximateTerm k hk hc hs f hf A K L hA hK D b j) := by
  rw [continuous_iff_continuousAt]
  intro v
  let G := approximateTerm k hk hc hs f hf A K L hA hK D b j
  let C : ℝ := (K j : ℝ) * ‖D j‖ + (L j : ℝ) *
    smoothConstant (p := p) (q := q) k * (‖D j‖ * ‖v‖ + ‖b j‖)
  change ContinuousAt G v
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / (max C 0 + 1), by positivity, ?_⟩
  intro u hu
  rw [dist_eq_norm] at hu ⊢
  have h₁ : ‖G u - G v‖ ≤ C * ‖u-v‖ :=
    approximateTerm_sub_le k hk hc hs f hf A K L hA hK D b j u v
  have h₂ : C ≤ max C 0 + 1 := by linarith [le_max_left C (0 : ℝ)]
  have h₃ : 0 < max C 0 + 1 := by positivity
  exact h₁.trans_lt ((mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)).trans_lt
    (by simpa [mul_comm (max C 0 + 1)] using (lt_div_iff₀ h₃).mp hu))

omit [CompleteSpace E] in
theorem approximateRhs_linear_growth (u : L2Cylinder p q E) :
    ‖approximateRhs k hk hc hs f hf A K L hA hK D b u‖ ≤
    ‖(compactKernelCLM k hk hc hs : L2Cylinder p q E →L[ℝ] L2Cylinder p q E)‖ *
      ∑ j, (K j : ℝ) * (‖D j‖ * ‖u‖ + ‖b j‖) := by
  let J : L2Cylinder p q E →L[ℝ] L2Cylinder p q E := compactKernelCLM k hk hc hs
  have h (j : ι) : ‖approximateTerm k hk hc hs f hf A K L hA hK D b j u‖ ≤
      (K j : ℝ) * (‖D j‖ * ‖u‖ + ‖b j‖) :=
    (coefficientLp_norm _ _ _ _).trans <| mul_le_mul_of_nonneg_left
      ((norm_add_le _ _).trans (add_le_add_right ((D j).le_opNorm u) _)) (K j).2
  rw [approximateRhs, norm_neg]
  apply (J.le_opNorm _).trans
  exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun j _ => h j)) (norm_nonneg _)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.approximateTerm_continuous
#print axioms Cusp.LocalConstruction.approximateRhs_linear_growth
