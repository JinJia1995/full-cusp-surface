import FriedrichsRepoActualSourceFirst
import FriedrichsRepoFrozenDefect

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 1500
variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

def repoFrozenTransport {r : ℝ} (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (U : L2Cylinder p q E) (g : Fin 3 → L2Cylinder p q E) : L2Cylinder p q E :=
  ∑ j, coefficientLp (approximateCoeff (Cusp.Cartesian.kernel hr i) f (A j) U)
    (approximateCoeff_measurable (Cusp.Cartesian.kernel hr i)
      (Cusp.Cartesian.smoothingBump 2 hr i).continuous_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed (repoKernel_tsupport_cell hr i hp hq)
      f hf (A j) (hA j).continuous U)
    (Filter.Eventually.of_forall fun x => hK j (f x + coveredKernel (Cusp.Cartesian.kernel hr i) U x))
    (g j)

/-- Uniform actual consistency on the six-jet existence interval.
The constant is chosen before the radius, state and jets, and the
background is charged only by its known positive jets. -/
theorem repo_uniform_frozen_defect
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume) (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (hF : ∀ β, β ≠ [] → β.length ≤ 2 → MemLp (cylinderJet ax β f) 2 volume)
    (Bf : ℝ) (hBf : 0 ≤ Bf) (hFb : ∀ β, β.length ≤ 3 → ∀ x, ‖cylinderJet ax β f x‖ ≤ Bf)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (T : ℝ) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {r : ℝ} (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E), ContDiff ℝ ∞ (u ∘ cover3) →
    ∀ (U : L2Cylinder p q E), (⇑U : Cylinder3 p q → E) =ᵐ[volume] u →
    ∀ (J : List (Fin 3) → L2Cylinder p q E),
      (∀ β, β.length ≤ 6 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u) →
      (∀ β, β.length ≤ 6 → ‖J β‖^2 ≤ T) →
      ‖repoApproximateRhs hr i hp hq f hf A K L hA hK b U +
        repoFrozenTransport hr i hp hq f hf A K L hA hK U (fun j => J [j]+b j)‖ ≤
      (Cusp.Cartesian.smoothingBump 2 hr i).rOut * C := by
  classical
  obtain ⟨Cemb,hCemb,hLow⟩ := repo_actual_state_low (p := p) (q := q) (E := E)
  let M : ℝ≥0 := ⟨Bf+Cemb*Real.sqrt T, add_nonneg hBf (mul_nonneg hCemb (Real.sqrt_nonneg _))⟩
  let P := fun β : List (Fin 3) => (eLpNorm (cylinderJet ax β f) 2 volume).toReal + (1+T)
  let H := fun k : Fin 3 => ∑ j, ((K j : ℝ)*P [j,k] + ((L j : ℝ)*M)*P [k])
  let C := (∑ j, H j) + ∑ j : Fin 3, (K j : ℝ) * ∑ _l : Fin 3, (1+T)
  have hP β : 0 ≤ P β := add_nonneg ENNReal.toReal_nonneg (by linarith)
  have hH k : 0 ≤ H k := Finset.sum_nonneg fun j _ =>
    add_nonneg (mul_nonneg (K j).2 (hP [j,k])) (mul_nonneg (mul_nonneg (L j).2 M.2) (hP [k]))
  refine ⟨C,add_nonneg (Finset.sum_nonneg fun j _ => hH j)
    (Finset.sum_nonneg fun j _ => mul_nonneg (K j).2 (Finset.sum_nonneg fun _ _ => by linarith)),?_⟩
  intro r hr i hp hq u hu U hU J hJ hW
  have hM j := hLow hr i hp hq f u hfs hu U hU J T Bf hT hJ hW hFb [j] (by simp)
  have htwo (β : List (Fin 3)) (hβ : β.length ≤ 2) : β.length ≤ 6 := hβ.trans (by decide)
  have hn β (hβ : β.length ≤ 6) : ‖J β‖ ≤ 1+T := by
    have h := hW β hβ
    nlinarith [sq_nonneg (‖J β‖-1)]
  have hQ (k : Fin 3) : ∃ Q : L2Cylinder p q E,
      (⇑Q : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [k] (repoTransportSource hr i f A U) ∧
      ‖Q‖ ≤ H k := by
    obtain ⟨Q,hQ,hQN⟩ := repo_actual_source_first_jet_bound hr i hp hq f u hfs hu U hU J
      (fun β hβ => hJ β (htwo β hβ)) hF A K L hA hK hAs M hM k
    refine ⟨Q,hQ,hQN.trans (Finset.sum_le_sum (fun j _ => ?_))⟩
    apply add_le_add
    · exact mul_le_mul_of_nonneg_left (add_le_add_left (hn [j,k] (by simp)) _) (K j).2
    · exact mul_le_mul_of_nonneg_left (add_le_add_left (hn [k] (by simp)) _) (mul_nonneg (L j).2 M.2)
  choose Q hQ hQN using hQ
  have hd := repo_frozen_transport_L2_defect hr i hp hq f hf hfs A K L hA hK hAs b hb u hu U hU J
    (fun β hβ => hJ β (htwo β hβ)) Q hQ
  change ‖repoApproximateRhs hr i hp hq f hf A K L hA hK b U +
    repoFrozenTransport hr i hp hq f hf A K L hA hK U (fun j => J [j]+b j)‖ ≤ _ at hd
  refine hd.trans (mul_le_mul_of_nonneg_left (add_le_add (Finset.sum_le_sum fun j _ => hQN j)
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun l _ => hn [j,l] (by simp)) (K j).2))
    (Cusp.Cartesian.smoothingBump 2 hr i).rOut_pos.le)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_uniform_frozen_defect
