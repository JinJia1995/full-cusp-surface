import FriedrichsCoefficientSpatial
import FriedrichsSummedEnergy

namespace Cusp.LocalConstruction
open MeasureTheory Strip
open scoped ContDiff InnerProductSpace NNReal
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [SecondCountableTopology (E →L[ℝ] E)]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Assembles radius-independent estimates for all spatial principal
terms into the actual finite weighted energy. Time operator derivative
and lower-order source norm enter through their separate bounds. -/
theorem repo_weighted_jet_sum_estimate
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ 1 (V ∘ cover3))
    (B : E → E →L[ℝ] E) (A : Fin 3 → E → E →L[ℝ] E)
    (hBs : ContDiff ℝ 1 B) (hAs : ∀ j, ContDiff ℝ 1 (A j))
    (hBm : AEStronglyMeasurable (B ∘ V) volume) (hAm : ∀ j, AEStronglyMeasurable (A j ∘ V) volume)
    {K L Mv : ℝ≥0} (hK : ∀ y, ‖B y‖ ≤ K) (hL : LipschitzWith L B)
    (M N : Fin 3 → ℝ≥0) (hM : ∀ j y, ‖A j y‖ ≤ M j)
    (hN : ∀ j, LipschitzWith (N j) (A j))
    (hMv : ∀ z j, ‖fderiv ℝ (V ∘ cover3) z (ax j)‖ ≤ Mv)
    (hBS : ∀ x v w, ⟪B (V x) v,w⟫_ℝ = ⟪v,B (V x) w⟫_ℝ)
    (hBA : ∀ j x v w, ⟪(B (V x)).comp (A j (V x)) v,w⟫_ℝ =
      ⟪v,(B (V x)).comp (A j (V x)) w⟫_ℝ)
    (s : Finset (List (Fin 3))) (W : List (Fin 3) → ℝ → L2Cylinder p q E)
    (R : List (Fin 3) → L2Cylinder p q E)
    {S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E}
    {S' : L2Cylinder p q E →L[ℝ] L2Cylinder p q E} {t : ℝ}
    (hS : HasDerivAt S S' t)
    (hSt : S t = coefficientCLM (B ∘ V) hBm (Filter.Eventually.of_forall fun x => hK (V x)))
    (hW : ∀ β ∈ s, HasDerivAt (W β)
      (-(∑ j, repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
        (Filter.Eventually.of_forall fun x => hM j (V x))
        (repoDerivativeCLM hr i hp hq (ax j) (W β t)))) + R β) t)
    {c D F T : ℝ} (hc : 0 < c) (hF : 0 ≤ F)
    (hCo : ∀ v, c * ‖v‖^2 ≤ ⟪S t v,v⟫_ℝ)
    (hD : ‖S'‖ ≤ D) (hSB : ‖S t‖ ≤ K)
    (hR : ∀ β ∈ s, ‖R β‖ ≤ F)
    (hT : (∑ β ∈ s, ⟪S t (W β t), W β t⟫_ℝ) ≤ c*T) :
    let ρ := ∑ j : Fin 3,
      ((((L * M j + K * N j) * (3 * Mv) : ℝ≥0) : ℝ)/2 +
        ((L*(3*Mv) : ℝ≥0) : ℝ)*(M j : ℝ)*
          (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z (ax j)‖))
    |deriv (fun τ => ∑ β ∈ s, ⟪S τ (W β τ), W β τ⟫_ℝ) t| ≤
      (D + 2*ρ) * (∑ β ∈ s, ‖W β t‖^2) + s.card * (2*K*F*(1+T)) := by
  classical
  intro ρ
  let Pj := fun β j => repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
        (Filter.Eventually.of_forall fun x => hM j (V x))
        (repoDerivativeCLM hr i hp hq (ax j) (W β t)))
  let P := fun β => ∑ j : Fin 3, Pj β j
  have hSym (v w : L2Cylinder p q E) : ⟪S t v,w⟫_ℝ = ⟪v,S t w⟫_ℝ := by
    rw [hSt]
    exact coefficientCLM_selfadjoint (B ∘ V) hBm _
      (Filter.Eventually.of_forall hBS) v w
  have hP (β : List (Fin 3)) : |⟪S t (W β t),P β⟫_ℝ| ≤ ρ * ‖W β t‖^2 := by
    change |⟪S t (W β t),∑ j, Pj β j⟫_ℝ| ≤ _
    rw [inner_sum]
    have hh : |∑ j : Fin 3, ⟪S t (W β t), Pj β j⟫_ℝ| ≤
        ∑ j : Fin 3, |⟪S t (W β t), Pj β j⟫_ℝ| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j => ⟪S t (W β t), Pj β j⟫_ℝ))
    refine hh.trans ?_
    rw [hSt]
    dsimp only [ρ]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    exact repo_principal_pair_of_state_gradient hr i hp hq V hV B (A j) hBs (hAs j) hBm (hAm j)
      hK (hM j) hL (hN j) hMv hBS (hBA j) j (W β t)
  exact summed_weighted_energy_bound s W P R hS hW hSym hc K.2 hF hCo hD hSB
    (fun β _ => hP β) hR hT

theorem repo_weighted_jet_sum_sqrt_estimate
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (V : Cylinder3 p q → E) (hV : ContDiff ℝ 1 (V ∘ cover3))
    (B : E → E →L[ℝ] E) (A : Fin 3 → E → E →L[ℝ] E)
    (hBs : ContDiff ℝ 1 B) (hAs : ∀ j, ContDiff ℝ 1 (A j))
    (hBm : AEStronglyMeasurable (B ∘ V) volume) (hAm : ∀ j, AEStronglyMeasurable (A j ∘ V) volume)
    {K L Mv : ℝ≥0} (hK : ∀ y, ‖B y‖ ≤ K) (hL : LipschitzWith L B)
    (M N : Fin 3 → ℝ≥0) (hM : ∀ j y, ‖A j y‖ ≤ M j)
    (hN : ∀ j, LipschitzWith (N j) (A j))
    (hMv : ∀ z j, ‖fderiv ℝ (V ∘ cover3) z (ax j)‖ ≤ Mv)
    (hBS : ∀ x v w, ⟪B (V x) v,w⟫_ℝ = ⟪v,B (V x) w⟫_ℝ)
    (hBA : ∀ j x v w, ⟪(B (V x)).comp (A j (V x)) v,w⟫_ℝ =
      ⟪v,(B (V x)).comp (A j (V x)) w⟫_ℝ)
    (s : Finset (List (Fin 3))) (W : List (Fin 3) → ℝ → L2Cylinder p q E)
    (R : List (Fin 3) → L2Cylinder p q E)
    {S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E}
    {S' : L2Cylinder p q E →L[ℝ] L2Cylinder p q E} {t : ℝ}
    (hS : HasDerivAt S S' t)
    (hSt : S t = coefficientCLM (B ∘ V) hBm (Filter.Eventually.of_forall fun x => hK (V x)))
    (hW : ∀ β ∈ s, HasDerivAt (W β)
      (-(∑ j, repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
        (Filter.Eventually.of_forall fun x => hM j (V x))
        (repoDerivativeCLM hr i hp hq (ax j) (W β t)))) + R β) t)
    {c D F T : ℝ} (hc : 0 < c) (hF : 0 ≤ F)
    (hCo : ∀ v, c * ‖v‖^2 ≤ ⟪S t v,v⟫_ℝ)
    (hD : ‖S'‖ ≤ D) (hSB : ‖S t‖ ≤ K)
    (hR : ∀ β ∈ s, ‖R β‖ ≤ F)
    (hT : (∑ β ∈ s, ⟪S t (W β t), W β t⟫_ℝ) ≤ c*T) :
    let ρ := ∑ j : Fin 3,
      ((((L * M j + K * N j) * (3 * Mv) : ℝ≥0) : ℝ)/2 +
        ((L*(3*Mv) : ℝ≥0) : ℝ)*(M j : ℝ)*
          (∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z (ax j)‖))
    |deriv (fun τ => ∑ β ∈ s, ⟪S τ (W β τ), W β τ⟫_ℝ) t| ≤
      (D + 2*ρ) * (∑ β ∈ s, ‖W β t‖^2) + s.card * (2*K*F*(Real.sqrt T)) := by
  classical
  intro ρ
  let Pj := fun β j => repoKernelCLM hr i hp hq (coefficientLp (A j ∘ V) (hAm j)
        (Filter.Eventually.of_forall fun x => hM j (V x))
        (repoDerivativeCLM hr i hp hq (ax j) (W β t)))
  let P := fun β => ∑ j : Fin 3, Pj β j
  have hSym (v w : L2Cylinder p q E) : ⟪S t v,w⟫_ℝ = ⟪v,S t w⟫_ℝ := by
    rw [hSt]
    exact coefficientCLM_selfadjoint (B ∘ V) hBm _
      (Filter.Eventually.of_forall hBS) v w
  have hP (β : List (Fin 3)) : |⟪S t (W β t),P β⟫_ℝ| ≤ ρ * ‖W β t‖^2 := by
    change |⟪S t (W β t),∑ j, Pj β j⟫_ℝ| ≤ _
    rw [inner_sum]
    have hh : |∑ j : Fin 3, ⟪S t (W β t), Pj β j⟫_ℝ| ≤
        ∑ j : Fin 3, |⟪S t (W β t), Pj β j⟫_ℝ| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le Finset.univ (fun j => ⟪S t (W β t), Pj β j⟫_ℝ))
    refine hh.trans ?_
    rw [hSt]
    dsimp only [ρ]
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j _
    exact repo_principal_pair_of_state_gradient hr i hp hq V hV B (A j) hBs (hAs j) hBm (hAm j)
      hK (hM j) hL (hN j) hMv hBS (hBA j) j (W β t)
  exact summed_weighted_energy_sqrt_bound s W P R hS hW hSym hc K.2 hF hCo hD hSB
    (fun β _ => hP β) hR hT

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_weighted_jet_sum_estimate

#print axioms Cusp.LocalConstruction.repo_weighted_jet_sum_sqrt_estimate
