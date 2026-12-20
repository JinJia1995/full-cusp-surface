import FriedrichsPointwiseLipschitz
import FriedrichsLpCoefficient
import FriedrichsPicardFixed

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal NNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

variable (k : Point 2 → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
  (hs : tsupport k ⊆ kernelCell p q)
variable (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)

def approximateCoeff (A : E → E →L[ℝ] E) (u : L2Cylinder p q E)
    (x : Cylinder3 p q) : E →L[ℝ] E := A (f x + coveredKernel k u x)

omit [CompleteSpace E] in
include hk hc hs hf in
theorem approximateCoeff_measurable (A : E → E →L[ℝ] E) (hA : Continuous A)
    (u : L2Cylinder p q E) : AEStronglyMeasurable (approximateCoeff k f A u) volume := by
  have h := (Lp.aestronglyMeasurable (compactKernelCLM k hk hc hs u)).congr
    (compactKernel_ae k hk hc hs u)
  exact hA.comp_aestronglyMeasurable (hf.add h)

variable {ι : Type} [Fintype ι] (A : ι → E → E →L[ℝ] E)
variable (K L : ι → ℝ≥0) (hA : ∀ j, LipschitzWith (L j) (A j))
variable (hK : ∀ j x, ‖A j x‖ ≤ K j)
variable (D : ι → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
variable (b : ι → L2Cylinder p q E)

def approximateTerm (j : ι) (u : L2Cylinder p q E) : L2Cylinder p q E :=
  coefficientLp (approximateCoeff k f (A j) u)
    (approximateCoeff_measurable k hk hc hs f hf (A j) (hA j).continuous u)
    (Filter.Eventually.of_forall fun x => hK j (f x + coveredKernel k u x)) (D j u + b j)

def approximateRhs (u : L2Cylinder p q E) : L2Cylinder p q E :=
  -(compactKernelCLM k hk hc hs) (∑ j, approximateTerm k hk hc hs f hf A K L hA hK D b j u)

def smoothConstant : ℝ := (eLpNorm k 2 (volume.restrict (kernelCell p q))).toReal

omit [CompleteSpace E] [Fintype ι] in
theorem approximateTerm_sub_le (j : ι) (u v : L2Cylinder p q E) :
    ‖approximateTerm k hk hc hs f hf A K L hA hK D b j u -
       approximateTerm k hk hc hs f hf A K L hA hK D b j v‖ ≤
    ((K j : ℝ) * ‖D j‖ + (L j : ℝ) * smoothConstant (p := p) (q := q) k *
      (‖D j‖ * ‖v‖ + ‖b j‖)) * ‖u-v‖ := by
  classical
  have hsc : 0 ≤ smoothConstant (p := p) (q := q) k := ENNReal.toReal_nonneg
  have hM : ∀ᵐ x ∂(volume : Measure (Cylinder3 p q)),
      ‖approximateCoeff k f (A j) u x - approximateCoeff k f (A j) v x‖ ≤
        ((L j : ℝ) * smoothConstant (p := p) (q := q) k) * ‖u-v‖ := by
    apply Filter.Eventually.of_forall
    intro x
    have hh := (lipschitzWith_iff_norm_sub_le.mp (hA j)) (f x + coveredKernel k u x)
      (f x + coveredKernel k v x)
    rw [add_sub_add_left_eq_sub] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left
      (compactKernel_pointwise_lipschitz k hk hc hs u v x) (L j).2).trans_eq
        (mul_assoc _ _ _).symm)
  unfold approximateTerm
  apply (coefficientLp_sub_le _ _ _ _ _ _ hM _ _).trans
  rw [add_sub_add_right_eq_sub, ← map_sub]
  have h₁ := mul_le_mul_of_nonneg_left ((D j).le_opNorm (u-v)) (K j).2
  have h₂ : ‖D j v + b j‖ ≤ ‖D j‖ * ‖v‖ + ‖b j‖ :=
    (norm_add_le _ _).trans (add_le_add_right ((D j).le_opNorm v) _)
  calc
    _ ≤ (K j : ℝ) * (‖D j‖ * ‖u-v‖) +
      ((L j : ℝ) * smoothConstant (p := p) (q := q) k * ‖u-v‖) *
        (‖D j‖ * ‖v‖ + ‖b j‖) :=
      add_le_add h₁ (mul_le_mul_of_nonneg_left h₂
        (mul_nonneg (mul_nonneg (L j).2 hsc) (norm_nonneg _)))
    _ = _ := by ring


omit [CompleteSpace E] in
theorem approximateRhs_closedBall_bound (u v w : L2Cylinder p q E)
    (_hu : u ∈ Metric.closedBall w 1) (hv : v ∈ Metric.closedBall w 1) :
    ‖approximateRhs k hk hc hs f hf A K L hA hK D b u -
       approximateRhs k hk hc hs f hf A K L hA hK D b v‖ ≤
      (‖(compactKernelCLM k hk hc hs : L2Cylinder p q E →L[ℝ] L2Cylinder p q E)‖ *
        ∑ j, ((K j : ℝ) * ‖D j‖ + (L j : ℝ) * smoothConstant (p := p) (q := q) k *
            (‖D j‖ * (1 + ‖w‖) + ‖b j‖))) * ‖u-v‖ := by
  classical
  let J : L2Cylinder p q E →L[ℝ] L2Cylinder p q E := compactKernelCLM k hk hc hs
  let G := approximateTerm k hk hc hs f hf A K L hA hK D b
  have hv' : ‖v‖ ≤ 1 + ‖w‖ := calc
    ‖v‖ = ‖v-w+w‖ := by rw [sub_add_cancel]
    _ ≤ ‖v-w‖ + ‖w‖ := norm_add_le _ _
    _ ≤ _ := add_le_add_right (by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv) _
  change ‖-J (∑ j, G j u) - -J (∑ j, G j v)‖ ≤ _
  have hneg : -J (∑ j, G j u) - -J (∑ j, G j v) =
      -(J (∑ j, G j u) - J (∑ j, G j v)) := by abel
  rw [hneg, norm_neg, ← map_sub, ← Finset.sum_sub_distrib]
  apply (J.le_opNorm _).trans
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg J)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j _
  apply (approximateTerm_sub_le k hk hc hs f hf A K L hA hK D b j u v).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  gcongr
  exact mul_nonneg (L j).2 ENNReal.toReal_nonneg

theorem approximateRhs_local_solution (u₀ : L2Cylinder p q E) :
    ∃ τ > (0 : ℝ), ∃ U : ℝ → L2Cylinder p q E, U 0 = u₀ ∧
      ∀ t ∈ Ioo (-τ) τ,
        HasDerivAt U (approximateRhs k hk hc hs f hf A K L hA hK D b (U t)) t := by
  let F := approximateRhs k hk hc hs f hf A K L hA hK D b
  let c := ‖(compactKernelCLM k hk hc hs : L2Cylinder p q E →L[ℝ] L2Cylinder p q E)‖ *
        ∑ j, ((K j : ℝ) * ‖D j‖ + (L j : ℝ) * smoothConstant (p := p) (q := q) k *
            (‖D j‖ * (1 + ‖u₀‖) + ‖b j‖))
  let C : ℝ≥0 := ⟨max c 0, le_max_right _ _⟩
  have hLip : LipschitzOnWith C F (Metric.closedBall u₀ 1) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro u hu v hv
    apply (approximateRhs_closedBall_bound k hk hc hs f hf A K L hA hK D b u v u₀ hu hv).trans
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hNorm : ∀ v ∈ Metric.closedBall u₀ 1, ‖F v‖ ≤ (C : ℝ) + ‖F u₀‖ := by
    intro v hv
    have h := lipschitzOnWith_iff_norm_sub_le.mp hLip hv
      (Metric.mem_closedBall_self zero_le_one)
    have hv' : ‖v-u₀‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_eq_norm] using hv
    calc
      ‖F v‖ = ‖F v - F u₀ + F u₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖F v - F u₀‖ + ‖F u₀‖ := norm_add_le _ _
      _ ≤ (C : ℝ) * 1 + ‖F u₀‖ :=
        add_le_add_right (h.trans (mul_le_mul_of_nonneg_left hv' C.2)) _
      _ = _ := by ring
  exact twoSided_of_ball_lipschitz F u₀ (by positivity) hLip hNorm

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.approximateTerm_sub_le
#print axioms Cusp.LocalConstruction.approximateRhs_local_solution
