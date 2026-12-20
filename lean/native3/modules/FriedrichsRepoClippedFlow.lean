import FriedrichsClippedPicard
import FriedrichsApproximateGrowth
import FriedrichsRepoODE

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped NNReal ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- A trajectory of the clipped actual repo vector field on any
prescribed time window. The clipping changes nothing below the chosen
norm cutoff, which the uniform energy will keep strictly inactive. -/
theorem repo_clipped_flow_on_window
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p / 2) (hq : r ≤ q / 2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (A : Fin 3 → E → E →L[ℝ] E)
    (K L : Fin 3 → ℝ≥0) (hA : ∀ j, LipschitzWith (L j) (A j))
    (hK : ∀ j x, ‖A j x‖ ≤ K j) (b : Fin 3 → L2Cylinder p q E)
    (u₀ : L2Cylinder p q E) {R T : ℝ} (hR : 0 < R) (hT : 0 < T) :
    ∃ U : ℝ → L2Cylinder p q E, U 0 = u₀ ∧ ContinuousOn U (Ioo (-T) T) ∧
      ∀ t ∈ Ioo (-T) T, ‖U t‖ ≤ R →
        HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let hk : Continuous k := (Cusp.Cartesian.smoothingBump 2 hr i).continuous_normed
  let hc : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  let hs := repoKernel_tsupport_cell hr i hp hq
  let J : L2Cylinder p q E →L[ℝ] L2Cylinder p q E := compactKernelCLM k hk hc hs
  let D := fun j : Fin 3 => repoDerivativeCLM hr i hp hq (Pi.single j (1 : ℝ)) (E := E)
  let G := approximateTerm k hk hc hs f hf A K L hA hK D b
  let F := repoApproximateRhs hr i hp hq f hf A K L hA hK b
  let Lip := ‖J‖ * ∑ j, ((K j : ℝ) * ‖D j‖ + (L j : ℝ) * smoothConstant (p := p) (q := q) k *
            (‖D j‖ * R + ‖b j‖))
  let C := ‖J‖ * ∑ j, (K j : ℝ) * (‖D j‖ * R + ‖b j‖)
  let Lip' : ℝ≥0 := ⟨max Lip 0, le_max_right _ _⟩
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg J) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (K j).2 (add_nonneg (mul_nonneg (norm_nonneg (D j)) hR.le) (norm_nonneg (b j))))
  have hLip : LipschitzOnWith Lip' F (Metric.closedBall 0 R) := by
    apply lipschitzOnWith_iff_norm_sub_le.mpr
    intro u _ v hv
    have hv' : ‖v‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    change ‖-J (∑ j, G j u) - -J (∑ j, G j v)‖ ≤ (Lip' : ℝ) * ‖u-v‖
    have hneg : -J (∑ j, G j u) - -J (∑ j, G j v) =
        -(J (∑ j, G j u) - J (∑ j, G j v)) := by abel
    rw [hneg, norm_neg, ← map_sub, ← Finset.sum_sub_distrib]
    refine (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg J)).trans ?_)
    have hterm (j : Fin 3) : ‖G j u - G j v‖ ≤
        ((K j : ℝ) * ‖D j‖ + (L j : ℝ) * smoothConstant (p := p) (q := q) k *
          (‖D j‖ * R + ‖b j‖)) * ‖u-v‖ := by
      refine (approximateTerm_sub_le k hk hc hs f hf A K L hA hK D b j u v).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      gcongr
      exact mul_nonneg (L j).2 ENNReal.toReal_nonneg
    have hs' := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (fun j _ => hterm j)) (norm_nonneg J)
    rw [← Finset.sum_mul, ← mul_assoc] at hs'
    exact hs'.trans (mul_le_mul_of_nonneg_right (le_max_left Lip 0) (norm_nonneg _))
  have hBd v (hv : v ∈ Metric.closedBall (0 : L2Cylinder p q E) R) : ‖F v‖ ≤ C := by
    have hv' : ‖v‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    refine (approximateRhs_linear_growth k hk hc hs f hf A K L hA hK D b v).trans ?_
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
      mul_le_mul_of_nonneg_left (add_le_add_right
        (mul_le_mul_of_nonneg_left hv' (norm_nonneg (D j))) ‖b j‖) (K j).2)) (norm_nonneg J)
  exact clipped_flow_on_any_window F u₀ hR hT hC hLip hBd

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_clipped_flow_on_window
