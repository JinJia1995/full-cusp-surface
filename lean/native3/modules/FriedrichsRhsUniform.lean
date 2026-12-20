import FriedrichsRepoJetIncrement
import FriedrichsKernelUniform

namespace Cusp.LocalConstruction
open MeasureTheory Strip Filter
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

omit [CompleteSpace E] [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem lp_finset_sum_norm_ae {I : Type*} (s : Finset I)
    (u : I → L2Cylinder p q E) (M : I → ℝ)
    (h : ∀ j ∈ s, ∀ᵐ x ∂volume, ‖u j x‖ ≤ M j) :
    ∀ᵐ x ∂volume, ‖(∑ j ∈ s, u j) x‖ ≤ ∑ j ∈ s, M j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := (volume : Measure (Cylinder3 p q)))]
      with x hx
    rw [hx]
    simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ j ∈ s, u j),
      h a (Finset.mem_insert_self _ _),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
      with x hx h₁ h₂
    rw [hx]
    exact (norm_add_le _ _).trans (add_le_add h₁ h₂)

omit [CompleteSpace E] in
/-- For the actual cutoff RHS, a uniform bound on its input derivatives
gives a uniform bound on the smoothed time derivative, without inverse
powers of the smoothing radius. -/
theorem repoApproximateRhs_smoothed_uniform
    (v : L2Cylinder p q E) (M : Fin 3 → ℝ)
    (hM : ∀ j, ∀ᵐ x ∂volume,
      ‖(repoDerivativeCLM hr i hp hq (Pi.single j 1) v + b j) x‖ ≤ M j)
    (x : Cylinder3 p q) :
    ‖coveredKernel (Cusp.Cartesian.kernel hr i)
        (repoApproximateRhs hr i hp hq f hf A K L hA hK b v) x‖ ≤
      ∑ j, (K j : ℝ) * M j := by
  let G := fun j => repoApproximateTerm hr i hp hq f hf A K L hA hK b j v
  have hg : ∀ j, ∀ᵐ x ∂volume, ‖G j x‖ ≤ (K j : ℝ) * M j := by
    intro j
    let k := Cusp.Cartesian.kernel (n := 2) hr i
    let C := approximateCoeff k f (A j) v
    let w := repoDerivativeCLM hr i hp hq (Pi.single j 1) v + b j
    have hC : AEStronglyMeasurable C volume :=
      approximateCoeff_measurable k
        ((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).continuous
        (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
        (repoKernel_tsupport_cell hr i hp hq) f hf (A j) (hA j).continuous v
    have hbound : ∀ᵐ x ∂volume, ‖C x‖ ≤ K j := Filter.Eventually.of_forall fun x =>
      hK j (f x + coveredKernel k v x)
    filter_upwards [coefficientLp_ae C hC hbound w, hM j] with x hx hx'
    change ‖coefficientLp C hC hbound w x‖ ≤ _
    rw [hx]
    exact ((A j (f x + coveredKernel (Cusp.Cartesian.kernel hr i) v x)).le_opNorm _).trans
      (mul_le_mul (hK j _) hx' (norm_nonneg _) (K j).2)
  have hsum := lp_finset_sum_norm_ae Finset.univ G (fun j => (K j : ℝ) * M j) (fun j _ => hg j)
  have h₁ (y : Cylinder3 p q) := repoKernel_uniform_bound hr i hp hq (∑ j, G j) hsum y
  have h₂ : ∀ᵐ y ∂volume, ‖(repoApproximateRhs hr i hp hq f hf A K L hA hK b v) y‖ ≤
      ∑ j, (K j : ℝ) * M j := by
    change ∀ᵐ y ∂volume, ‖(-(repoKernelCLM hr i hp hq (∑ j, G j))) y‖ ≤ _
    filter_upwards [Lp.coeFn_neg (repoKernelCLM hr i hp hq (∑ j, G j)),
      compactKernel_ae _ _ _ (repoKernel_tsupport_cell hr i hp hq) (∑ j, G j)] with y h₃ h₄
    rw [h₃, Pi.neg_apply, norm_neg]
    change ‖compactKernelCLM (Cusp.Cartesian.kernel hr i)
      ((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).continuous
      (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (repoKernel_tsupport_cell hr i hp hq) (∑ j, G j) y‖ ≤ _
    exact (congrArg norm h₄).trans_le (h₁ y)
  exact repoKernel_uniform_bound hr i hp hq _ h₂ x

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoApproximateRhs_smoothed_uniform
