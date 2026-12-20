import FriedrichsRepoFirstJetConsistency
import FriedrichsCoefficientOperator
import FriedrichsFrozenCompare

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 1500
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- Consistency of the actual repo trajectory with the transport
equation whose coefficients are frozen at the actual smoothed state.
Only the two spatial orders of the perturbation and one spatial
order of the actual nonlinear source are charged in the defect. -/
theorem repo_frozen_transport_L2_defect
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (u : Cylinder3 p q → E) (hus : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (J : List (Fin 3) → L2Cylinder p q E)
    (hJ : ∀ β, β.length ≤ 2 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (Q : Fin 3 → L2Cylinder p q E)
    (hQ : ∀ j, (⇑(Q j) : Cylinder3 p q → E) =ᵐ[volume]
      cylinderJet ax [j] (repoTransportSource hr i f A U)) :
    let V := fun x => f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x
    let hAm := fun j => approximateCoeff_measurable (Cusp.Cartesian.kernel hr i)
      (Cusp.Cartesian.smoothingBump 2 hr i).continuous_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed (repoKernel_tsupport_cell hr i hp hq)
      f hf (A j) (hA j).continuous U
    ‖repoApproximateRhs hr i hp hq f hf A K L hA hK b U +
      ∑ j, coefficientLp (A j ∘ V) (hAm j)
        (Filter.Eventually.of_forall fun x => hK j (V x)) (J [j]+b j)‖ ≤
      (Cusp.Cartesian.smoothingBump 2 hr i).rOut *
        ((∑ j, ‖Q j‖) + ∑ j : Fin 3, (K j : ℝ) * (∑ l : Fin 3, ‖J [j,l]‖)) := by
  classical
  intro V hAm
  let a := (Cusp.Cartesian.smoothingBump 2 hr i).rOut
  let Jm := repoKernelCLM hr i hp hq (E := E)
  let Cj := fun j => coefficientCLM (A j ∘ V) (hAm j)
    (Filter.Eventually.of_forall fun x => hK j (V x))
  let w := fun j => repoDerivativeCLM hr i hp hq (ax j) U
  let G := ∑ j, Cj j (w j+b j)
  have hG' : G = ∑ j, repoApproximateTerm hr i hp hq f hf A K L hA hK b j U := rfl
  have hG : (⇑G : Cylinder3 p q → E) =ᵐ[volume] repoTransportSource hr i f A U := by
    rw [hG']
    exact repoTransportSource_ae hr i hp hq f hf A K L hA hK b hfs hb U
  have hB : ‖G-Jm G‖ ≤ a * ∑ j, ‖Q j‖ := by
    rw [norm_sub_rev]
    exact repoKernel_consistency_of_first_jets hr i hp hq (repoTransportSource hr i f A U)
      (repoTransportSource_smooth hr i f A hfs hAs U) G hG Q hQ
  have hdir (j : Fin 3) : ‖J [j] - w j‖ ≤ a * ∑ l : Fin 3, ‖J [j,l]‖ := by
    have he : w j = Jm (J [j]) := repoDerivative_eq_smooth_first_jet hr i hp hq u hus U hU
      (fun j => J [j]) (fun j => hJ [j] (by simp)) j
    rw [he, norm_sub_rev]
    have hlift : cylinderJet ax [j] u ∘ cover3 = mixed ax [j] (u ∘ cover3) :=
      funext (cylinderJet_cover3 ax [j] u)
    have hsm : ContDiff ℝ ∞ (cylinderJet ax [j] u ∘ cover3) := by
      rw [hlift]
      exact Cusp.Composition.smooth ax [j] hus
    have hjl (l : Fin 3) :
        cylinderJet ax [l] (cylinderJet ax [j] u) = cylinderJet ax [j,l] u := by
      unfold cylinderJet
      change (fun x => mixed ax [l] (cylinderJet ax [j] u ∘ cover3) (cylinderSection x)) = _
      rw [hlift]
      rfl
    exact repoKernel_consistency_of_first_jets hr i hp hq (cylinderJet ax [j] u)
      hsm (J [j]) (hJ [j] (by simp)) (fun l => J [j,l]) (fun l => by rw [hjl]; exact hJ [j,l] (by simp))
  have hC (j : Fin 3) : ‖Cj j (J [j]-w j)‖ ≤ a * ((K j : ℝ) * ∑ l : Fin 3, ‖J [j,l]‖) := by
    rw [show a * ((K j : ℝ) * ∑ l : Fin 3, ‖J [j,l]‖) =
      (K j : ℝ) * (a * ∑ l : Fin 3, ‖J [j,l]‖) from by ring]
    exact (coefficientLp_norm (A j ∘ V) (hAm j) (Filter.Eventually.of_forall fun x => hK j (V x))
      (J [j]-w j)).trans (mul_le_mul_of_nonneg_left (hdir j) (K j).2)
  change ‖repoApproximateRhs hr i hp hq f hf A K L hA hK b U +
    ∑ j, Cj j (J [j]+b j)‖ ≤ _
  have hExact := frozen_transport_defect Jm Cj (fun j => J [j]) w b
    (repoApproximateRhs hr i hp hq f hf A K L hA hK b U) (show
      repoApproximateRhs hr i hp hq f hf A K L hA hK b U = -Jm G from rfl)
  rw [hExact]
  have ht : ‖∑ j, Cj j (J [j]-w j)‖ ≤ a * ∑ j : Fin 3, (K j : ℝ) * ∑ l : Fin 3, ‖J [j,l]‖ := by
    rw [Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => hC j))
  change ‖G - Jm G + ∑ j, Cj j (J [j]-w j)‖ ≤
    a * ((∑ j, ‖Q j‖) + ∑ j : Fin 3, (K j : ℝ) * (∑ l : Fin 3, ‖J [j,l]‖))
  rw [mul_add]
  exact (norm_add_le _ _).trans (add_le_add hB ht)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_frozen_transport_L2_defect
