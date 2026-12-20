import FriedrichsRepoActualSlope

namespace Cusp.LocalConstruction
open MeasureTheory Strip Cusp.Chain
open scoped ContDiff NNReal InnerProductSpace
noncomputable section
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "sw" => StripNorm.words (Fin 3) 6

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem repo_six_energy_differentiable
    (S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E) (t : ℝ)
    (hS : DifferentiableAt ℝ S t) (hW : ∀ β ∈ sw, DifferentiableAt ℝ (W β) t) :
    DifferentiableAt ℝ (repoSixEnergy S W) t := by
  unfold repoSixEnergy
  exact (HasDerivAt.sum (fun β hβ => ((hS.clm_apply (hW β hβ)).inner ℝ (hW β hβ)).hasDerivAt)).differentiableAt

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem repo_six_energy_le_initial
    (S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E) (t : ℝ)
    (K : ℝ≥0) (hK : ‖S t‖ ≤ K) :
    repoSixEnergy S W t ≤ (K : ℝ) * ∑ β ∈ sw, ‖W β t‖^2 := by
  unfold repoSixEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro β _
  refine (real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ((K : ℝ) * ‖W β t‖) * ‖W β t‖ := mul_le_mul_of_nonneg_right
      (((S t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem repo_order_energy_differentiable
    (m : ℕ) (S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E) (t : ℝ)
    (hS : DifferentiableAt ℝ S t) (hW : ∀ β ∈ StripNorm.words (Fin 3) m, DifferentiableAt ℝ (W β) t) :
    DifferentiableAt ℝ (repoOrderEnergy m S W) t := by
  unfold repoOrderEnergy
  exact (HasDerivAt.sum (fun β hβ => ((hS.clm_apply (hW β hβ)).inner ℝ (hW β hβ)).hasDerivAt)).differentiableAt

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem repo_order_energy_le_initial
    (m : ℕ) (S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E)
    (W : List (Fin 3) → ℝ → L2Cylinder p q E) (t : ℝ)
    (K : ℝ≥0) (hK : ‖S t‖ ≤ K) :
    repoOrderEnergy m S W t ≤ (K : ℝ) * ∑ β ∈ StripNorm.words (Fin 3) m, ‖W β t‖^2 := by
  unfold repoOrderEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro β _
  refine (real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ((K : ℝ) * ‖W β t‖) * ‖W β t‖ := mul_le_mul_of_nonneg_right
      (((S t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 650000 in
theorem repo_smoothed_metric_differentiableAt
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    (U : ℝ → L2Cylinder p q E) (t : ℝ) (hU : DifferentiableAt ℝ U t) :
    DifferentiableAt ℝ (fun s => repoSmoothedMetric hr i hp hq f hf B hB K₀ hK₀ (U s)) t := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let hk : Continuous k := (Cusp.Cartesian.smoothingBump 2 hr i).continuous_normed
  let hs := repoKernel_tsupport_cell hr i hp hq
  let hc : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  change DifferentiableAt ℝ (fun s => smoothMetric k hk hc hs f hf B hB K₀ hK₀ (U s)) t
  have hDer : HasDerivAt U (deriv U t) t := hU.hasDerivAt
  let S : ℝ → L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
    fun s => smoothMetric k hk hc hs f hf B hB K₀ hK₀ (U s)
  change DifferentiableAt ℝ S t
  have h' : HasDerivAt S
      (smoothMetricDerivative k hk hc hs f hf B hB L₀ hL₀ (U t) (deriv U t)) t :=
    smoothMetric_hasDerivAt k hk hc hs f hf B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hDer
  exact ⟨(1 : ℝ →L[ℝ] ℝ).smulRight (smoothMetricDerivative k hk hc hs f hf B hB L₀ hL₀ (U t) (deriv U t)), h'⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_six_energy_differentiable
#print axioms Cusp.LocalConstruction.repo_six_energy_le_initial
#print axioms Cusp.LocalConstruction.repo_smoothed_metric_differentiableAt

#print axioms Cusp.LocalConstruction.repo_order_energy_differentiable
#print axioms Cusp.LocalConstruction.repo_order_energy_le_initial
