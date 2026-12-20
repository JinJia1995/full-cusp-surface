import FriedrichsKernelEval
import FriedrichsEnergyTime
import FriedrichsUniformTaylor
import FriedrichsApproximateRhs

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Filter
open scoped ENNReal NNReal ContDiff Topology InnerProductSpace
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable (k : Point 2 → ℝ) (hk : Continuous k) (hc : HasCompactSupport k)
  (hs : tsupport k ⊆ kernelCell p q)
variable (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
variable (B : E → E →L[ℝ] E) (hB : ContDiff ℝ 1 B)
variable (K L : ℝ≥0) (hK : ∀ x, ‖B x‖ ≤ K) (hL : LipschitzWith L B)

def smoothMetric (u : L2Cylinder p q E) : L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  coefficientCLM (approximateCoeff k f B u)
    (approximateCoeff_measurable k hk hc hs f hf B hB.continuous u)
    (Filter.Eventually.of_forall fun x => hK (f x + coveredKernel k u x))

def smoothMetricDerivativeField (u v : L2Cylinder p q E)
    (x : Cylinder3 p q) : E →L[ℝ] E :=
  fderiv ℝ B (f x + coveredKernel k u x) (coveredKernel k v x)

include hB hf hk hc hs in
theorem smoothMetricDerivativeField_measurable (u v : L2Cylinder p q E) :
    AEStronglyMeasurable (smoothMetricDerivativeField k f B u v) volume := by
  have hmeas (w : L2Cylinder p q E) : AEStronglyMeasurable (coveredKernel k w) volume :=
    (Lp.aestronglyMeasurable (compactKernelCLM k hk hc hs w)).congr
      (compactKernel_ae k hk hc hs w)
  exact (ContinuousLinearMap.id ℝ (E →L[ℝ] E →L[ℝ] E)).aestronglyMeasurable_comp₂
    ((hB.continuous_fderiv le_rfl).comp_aestronglyMeasurable (hf.add (hmeas u))) (hmeas v)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
include hL hk hc hs in
theorem smoothMetricDerivativeField_bound (u v : L2Cylinder p q E)
    (x : Cylinder3 p q) :
    ‖smoothMetricDerivativeField k f B u v x‖ ≤
      (L : ℝ) * (smoothConstant (p := p) (q := q) k * ‖v‖) := by
  unfold smoothMetricDerivativeField
  exact (((fderiv ℝ B (f x + coveredKernel k u x)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (compactKernel_pointwise_norm k hk hc hs v x) L.2)

def smoothMetricDerivative (u v : L2Cylinder p q E) :
    L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  coefficientCLM (smoothMetricDerivativeField k f B u v)
    (smoothMetricDerivativeField_measurable k hk hc hs f hf B hB u v)
    (Filter.Eventually.of_forall (smoothMetricDerivativeField_bound k hk hc hs f B L hL u v))

theorem smoothMetricDerivative_norm_le_of_pointwise (u v : L2Cylinder p q E)
    {M : ℝ} (hM₀ : 0 ≤ M) (hM : ∀ᵐ x ∂volume, ‖coveredKernel k v x‖ ≤ M)
    (hDB : ∀ z, ‖fderiv ℝ B z‖ ≤ L) :
    ‖smoothMetricDerivative k hk hc hs f hf B hB L hL u v‖ ≤ (L : ℝ) * M := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg L.2 hM₀)
  intro w
  let F := smoothMetricDerivativeField k f B u v
  have hF : ∀ᵐ x ∂volume, ‖F x‖ ≤ (L : ℝ) * M := by
    filter_upwards [hM] with x hx
    exact ((fderiv ℝ B (f x + coveredKernel k u x)).le_opNorm _).trans
      (mul_le_mul (hDB _) hx (norm_nonneg _) L.2)
  have he : smoothMetricDerivative k hk hc hs f hf B hB L hL u v w =
      coefficientLp F (smoothMetricDerivativeField_measurable k hk hc hs f hf B hB u v) hF w := by
    unfold smoothMetricDerivative
    rw [coefficientCLM_apply]
    apply Lp.ext
    filter_upwards [coefficientLp_ae _ _ _ w, coefficientLp_ae F _ hF w] with x hx hy
    exact hx.trans hy.symm
  rw [he]
  exact coefficientLp_norm _ _ _ _

/-- Differentiation of the actual smoothed multiplication operator along
the L² trajectory. A compact perturbation of a constant gives the
uniform continuity of dB needed for the operator-norm remainder. -/
theorem smoothMetric_hasDerivAt
    (B₀ : E →L[ℝ] E) (hsupp : HasCompactSupport (fun y => B y - B₀))
    {U : ℝ → L2Cylinder p q E} {v : L2Cylinder p q E} {t : ℝ} (h : HasDerivAt U v t) :
    HasDerivAt (fun s => smoothMetric k hk hc hs f hf B hB K hK (U s))
      (smoothMetricDerivative k hk hc hs f hf B hB L hL (U t) v) t := by
  have hder : HasCompactSupport (fderiv ℝ B) := by
    have he : fderiv ℝ (fun y => B y - B₀) = fderiv ℝ B := by
      funext y
      exact fderiv_sub_const B₀
    rw [← he]
    exact hsupp.fderiv ℝ
  have hunif := hder.uniformContinuous_of_continuous (hB.continuous_fderiv le_rfl)
  unfold smoothMetric smoothMetricDerivative
  apply coefficientCLM_hasDerivAt
  intro ε hε
  have hh := uniform_taylor_smoothed_path B (hB.differentiable le_rfl) hunif L.2
    (show 0 ≤ smoothConstant (p := p) (q := q) k from ENNReal.toReal_nonneg)
    (fun _ => norm_fderiv_le_of_lipschitz ℝ hL) f
    (compactKernelEval k hk hc hs) (compactKernelEval_norm_le k hk hc hs) h hε
  filter_upwards [hh] with s hs'
  exact Filter.Eventually.of_forall fun x => by
    simpa only [approximateCoeff, smoothMetricDerivativeField, compactKernelEval_apply] using hs' x

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.smoothMetric_hasDerivAt
#print axioms Cusp.LocalConstruction.smoothMetricDerivative_norm_le_of_pointwise
