import FriedrichsRepoSourceFirstNorm
import FriedrichsRepoActualPositive

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain Cusp.Reg
open scoped ContDiff ENNReal NNReal
noncomputable section
set_option maxRecDepth 1300
set_option maxHeartbeats 750000
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [CompleteSpace E] in
/-- L² bound for actual first jets of P(V). V itself need not be L². -/
theorem repo_actual_source_first_jet_bound
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f u : Cylinder3 p q → E) (hf : ContDiff ℝ ∞ (f ∘ cover3)) (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (U : L2Cylinder p q E) (hU : (⇑U : Cylinder3 p q → E) =ᵐ[volume] u)
    (J : List (Fin 3) → L2Cylinder p q E)
    (hJ : ∀ β, β.length ≤ 2 → (⇑(J β) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax β u)
    (hF : ∀ β, β ≠ [] → β.length ≤ 2 → MemLp (cylinderJet ax β f) 2 volume)
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j z, ‖A j z‖ ≤ K j)
    (hAs : ∀ j, ContDiff ℝ ∞ (A j))
    (M : ℝ≥0) (hM : ∀ j x, ‖cylinderJet ax [j] (fun y => f y +
      coveredKernel (Cusp.Cartesian.kernel hr i) U y) x‖ ≤ M) (k : Fin 3) :
    ∃ Q : L2Cylinder p q E,
      (⇑Q : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [k] (repoTransportSource hr i f A U) ∧
      ‖Q‖ ≤ ∑ j : Fin 3,
        ((K j : ℝ) * ((eLpNorm (cylinderJet ax [j,k] f) 2 volume).toReal + ‖J [j,k]‖) +
          ((L j : ℝ)*M) * ((eLpNorm (cylinderJet ax [k] f) 2 volume).toReal + ‖J [k]‖)) := by
  classical
  let V := fun y => f y + coveredKernel (Cusp.Cartesian.kernel hr i) U y
  let G := fun j x => A j (V x) (cylinderJet ax [j] V x)
  let Gk := fun j => cylinderJet ax [k] (G j)
  have hVs : ContDiff ℝ ∞ (V ∘ cover3) :=
    hf.add (coveredKernel_contDiff (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
      (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (Lp.memLp U))
  have hG (j : Fin 3) : ContDiff ℝ ∞ (G j ∘ cover3) := by
    have he : (G j ∘ cover3) = fun z => A j (V (cover3 z)) (mixed ax [j] (V ∘ cover3) z) :=
      funext fun z => congrArg (A j (V (cover3 z))) (cylinderJet_cover3 ax [j] V z)
    rw [he]
    exact ((hAs j).comp hVs).clm_apply (Cusp.Composition.smooth ax [j] hVs)
  have hVj β (hn : β ≠ []) (hl : β.length ≤ 2) :
      MemLp (cylinderJet ax β V) 2 volume ∧
        (eLpNorm (cylinderJet ax β V) 2 volume).toReal ≤
          (eLpNorm (cylinderJet ax β f) 2 volume).toReal + ‖J β‖ := by
    simpa only [Lp.norm_toLp] using repo_actual_state_positive_jet hr i hp hq f u hf hu U hU J 2
      hJ β hl (hF β hn hl)
  let P := fun j : Fin 3 =>
    ((K j : ℝ≥0∞) * eLpNorm (cylinderJet ax [j,k] V) 2 volume +
      (↑(L j*M) : ℝ≥0∞) * eLpNorm (cylinderJet ax [k] V) 2 volume)
  have hP j : eLpNorm (Gk j) 2 volume ≤ P j :=
    cylinderTransport_firstJet_norm V hVs (A j) (hAs j) (hK j) (hA j) j k (hM j)
      (hVj [k] (by simp) (by simp)).1 (hVj [j,k] (by simp) (by simp)).1
  have hPfin j : P j ≠ ∞ := ENNReal.add_ne_top.mpr ⟨
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hVj [j,k] (by simp) (by simp)).1.2.ne,
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hVj [k] (by simp) (by simp)).1.2.ne⟩
  have hGL (j : Fin 3) : MemLp (Gk j) 2 volume :=
    ⟨(measurable_cylinderJet ax [k] (G j) (hG j)).aestronglyMeasurable,
      (hP j).trans_lt (lt_top_iff_ne_top.mpr (hPfin j))⟩
  have he : cylinderJet ax [k] (repoTransportSource hr i f A U) = ∑ j : Fin 3, Gk j := by
    funext x
    rw [Finset.sum_apply]
    unfold cylinderJet
    have hsum : (repoTransportSource hr i f A U ∘ cover3) = ∑ j : Fin 3, G j ∘ cover3 := by
      funext z
      simp only [Finset.sum_apply, Function.comp_apply]
      rfl
    rw [hsum]
    exact (mixed_sum_local ax [k] Finset.univ (fun j => (hG j).contDiffAt)).2
  have hqL : MemLp (cylinderJet ax [k] (repoTransportSource hr i f A U)) 2 volume := by
    rw [he]
    exact memLp_finset_sum (Finset.univ : Finset (Fin 3)) (fun j _ => hGL j)
  refine ⟨hqL.toLp _, hqL.coeFn_toLp, ?_⟩
  have hn : eLpNorm (cylinderJet ax [k] (repoTransportSource hr i f A U)) 2 volume ≤ ∑ j : Fin 3, P j := by
    rw [he]
    exact (eLpNorm_sum_le (fun j _ => (hGL j).1) (by norm_num)).trans
      (Finset.sum_le_sum fun j _ => hP j)
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun j _ => hPfin j)) hn).trans ?_
  rw [ENNReal.toReal_sum (fun j _ => hPfin j)]
  apply Finset.sum_le_sum
  intro j _
  have hnp₁ : (K j : ℝ≥0∞) * eLpNorm (cylinderJet ax [j,k] V) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hVj [j,k] (by simp) (by simp)).1.2.ne
  have hnp₂ : (↑(L j*M) : ℝ≥0∞) * eLpNorm (cylinderJet ax [k] V) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (hVj [k] (by simp) (by simp)).1.2.ne
  calc
    (P j).toReal = (K j : ℝ) * (eLpNorm (cylinderJet ax [j,k] V) 2 volume).toReal +
         ((L j : ℝ)*M) * (eLpNorm (cylinderJet ax [k] V) 2 volume).toReal := by
      exact (ENNReal.toReal_add hnp₁ hnp₂).trans (by simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul])
    _ ≤ _ :=
      add_le_add (mul_le_mul_of_nonneg_left (hVj [j,k] (by simp) (by simp)).2 (K j).2)
        (mul_le_mul_of_nonneg_left (hVj [k] (by simp) (by simp)).2 (mul_nonneg (L j).2 M.2))

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_actual_source_first_jet_bound
