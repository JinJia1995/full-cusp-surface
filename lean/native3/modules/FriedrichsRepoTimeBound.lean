import FriedrichsActualSourceValue
import FriedrichsRepoActualLow
import FriedrichsTimeMetric
import FriedrichsRhsUniform

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal
noncomputable section
variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

/-- The actual time derivative of the multiplication metric is bounded by
the low jet bound on the actual smoothed state, without inverse radius. -/
theorem repo_metric_time_under_low_jet
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
    (hfs : ContDiff ℝ ∞ (f ∘ cover3))
    (A : Fin 3 → E → E →L[ℝ] E) (K L : Fin 3 → ℝ≥0)
    (hA : ∀ j, LipschitzWith (L j) (A j)) (hK : ∀ j y, ‖A j y‖ ≤ K j)
    (b : Fin 3 → L2Cylinder p q E)
    (hb : ∀ j, (⇑(b j) : Cylinder3 p q → E) =ᵐ[volume] cylinderJet ax [j] f)
    (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B) (K₀ L₀ : ℝ≥0)
    (hK₀ : ∀ y, ‖B y‖ ≤ K₀) (hL₀ : LipschitzWith L₀ B)
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    (U : ℝ → L2Cylinder p q E) (t : ℝ)
    (hU : HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t)
    (M : Fin 3 → ℝ) (hM₀ : ∀ j, 0 ≤ M j)
    (hM : ∀ j x, ‖cylinderJet ax [j] (fun y => f y +
      coveredKernel (Cusp.Cartesian.kernel hr i) (U t) y) x‖ ≤ M j) :
    let k := Cusp.Cartesian.kernel (n := 2) hr i
    let ker := Cusp.Cartesian.smoothingBump 2 hr i
    let hs := repoKernel_tsupport_cell hr i hp hq
    let S := fun s => smoothMetric k ker.continuous_normed ker.hasCompactSupport_normed
      hs f hf B hB K₀ hK₀ (U s)
    ∃ S', HasDerivAt S S' t ∧ ‖S'‖ ≤ (L₀ : ℝ) * ∑ j, (K j : ℝ) * M j := by
  dsimp only
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let ker := Cusp.Cartesian.smoothingBump 2 hr i
  let hs := repoKernel_tsupport_cell hr i hp hq
  let g := coveredKernel k (U t)
  let F := repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)
  have hg : ContDiff ℝ ∞ (g ∘ cover3) := coveredKernel_contDiff
    ker.hasCompactSupport_normed ker.contDiff_normed (Lp.memLp (U t))
  have hl (j : Fin 3) : ∀ᵐ x ∂volume,
      ‖(repoDerivativeCLM hr i hp hq (ax j) (U t) + b j) x‖ ≤ M j := by
    filter_upwards [Lp.coeFn_add (repoDerivativeCLM hr i hp hq (ax j) (U t)) (b j),
      repoDerivativeCLM_ae_jet hr i hp hq j (U t), hb j] with x hsum hdx hfx
    rw [hsum, Pi.add_apply, hdx, hfx, add_comm]
    exact (congrArg norm (cylinderJet_add [j] f g hfs hg x).symm).le.trans (hM j x)
  have hF := repoApproximateRhs_smoothed_uniform hr i hp hq f hf A K L hA hK b (U t) M hl
  refine ⟨_, smoothMetric_hasDerivAt k ker.continuous_normed ker.hasCompactSupport_normed
    hs f hf B hB K₀ L₀ hK₀ hL₀ B₀ hsupp hU, ?_⟩
  exact smoothMetricDerivative_norm_le_of_pointwise k ker.continuous_normed ker.hasCompactSupport_normed
    hs f hf B hB L₀ hL₀ (U t) F
    (Finset.sum_nonneg fun j _ => mul_nonneg (K j).2 (hM₀ j))
    (Filter.Eventually.of_forall hF) (fun _ => norm_fderiv_le_of_lipschitz ℝ hL₀)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repo_metric_time_under_low_jet
