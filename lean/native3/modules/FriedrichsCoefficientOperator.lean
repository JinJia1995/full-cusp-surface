import FriedrichsLpCoefficient
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Cusp.LocalConstruction
open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace
noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def coefficientCLM (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) :
    Lp E 2 μ →L[ℝ] Lp E 2 μ := by
  let L : Lp E 2 μ →ₗ[ℝ] Lp E 2 μ :=
    { toFun := coefficientLp A hA hK
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [coefficientLp_ae A hA hK (u+v), Lp.coeFn_add u v,
          Lp.coeFn_add (coefficientLp A hA hK u) (coefficientLp A hA hK v),
          coefficientLp_ae A hA hK u, coefficientLp_ae A hA hK v] with x h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₂, h₃]
        simp only [Pi.add_apply, map_add, h₄, h₅]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [coefficientLp_ae A hA hK (c • u), Lp.coeFn_smul c u,
          Lp.coeFn_smul c (coefficientLp A hA hK u),
          coefficientLp_ae A hA hK u] with x h₁ h₂ h₃ h₄
        rw [h₁, h₂]
        change A x (c • u x) = (↑(c • coefficientLp A hA hK u) : X → E) x
        rw [h₃]
        simp only [Pi.smul_apply, map_smul, h₄] }
  exact L.mkContinuous K (coefficientLp_norm A hA hK)

@[simp] theorem coefficientCLM_apply (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) (u : Lp E 2 μ) :
    coefficientCLM A hA hK u = coefficientLp A hA hK u := rfl

theorem coefficientCLM_residual_bound
    (A B D : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    (hD : AEStronglyMeasurable D μ)
    {K L M ε a : ℝ}
    (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) (hL : ∀ᵐ x ∂μ, ‖B x‖ ≤ L)
    (hM : ∀ᵐ x ∂μ, ‖D x‖ ≤ M) (hε : 0 ≤ ε)
    (h : ∀ᵐ x ∂μ, ‖A x - B x - a • D x‖ ≤ ε) :
    ‖coefficientCLM A hA hK - coefficientCLM B hB hL - a • coefficientCLM D hD hM‖ ≤ ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ hε
  intro u
  have he : (coefficientCLM A hA hK - coefficientCLM B hB hL -
      a • coefficientCLM D hD hM) u = coefficientLp (fun x => A x - B x - a • D x)
        ((hA.sub hB).sub (hD.const_smul a)) h u := by
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, coefficientCLM_apply]
    apply Lp.ext
    let P := coefficientLp A hA hK u
    let Q := coefficientLp B hB hL u
    let R := coefficientLp D hD hM u
    change ⇑(P - Q - a • R) =ᵐ[μ] _
    filter_upwards [Lp.coeFn_sub (P-Q) (a • R), Lp.coeFn_sub P Q, Lp.coeFn_smul a R,
      coefficientLp_ae A hA hK u, coefficientLp_ae B hB hL u,
      coefficientLp_ae D hD hM u, coefficientLp_ae _ _ h u] with x h₁ h₂ h₃ ha hb hd hh
    rw [h₁, hh]
    simp only [Pi.sub_apply, Pi.smul_apply, h₂, h₃, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply]
    rw [show P x = _ from ha, show Q x = _ from hb, show R x = _ from hd]
  rw [he]
  exact coefficientLp_norm _ _ _ _

/-- Uniform first-order expansion of the pointwise matrix yields the
operator-norm derivative on L². Smallness may be expressed a.e. at each
time and need not choose one exceptional set for every time. -/
theorem coefficientCLM_hasDerivAt
    (A : ℝ → X → E →L[ℝ] E) (D : X → E →L[ℝ] E)
    (hA : ∀ t, AEStronglyMeasurable (A t) μ) (hD : AEStronglyMeasurable D μ)
    (K : ℝ → ℝ) (hK : ∀ t, ∀ᵐ x ∂μ, ‖A t x‖ ≤ K t)
    {M t : ℝ} (hM : ∀ᵐ x ∂μ, ‖D x‖ ≤ M)
    (hr : ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝 t,
      ∀ᵐ x ∂μ, ‖A s x - A t x - (s-t) • D x‖ ≤ ε * ‖s-t‖) :
    HasDerivAt (fun s => coefficientCLM (A s) (hA s) (hK s))
      (coefficientCLM D hD hM) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [hr ε hε] with s hs
  exact coefficientCLM_residual_bound (A s) (A t) D (hA s) (hA t) hD
    (hK s) (hK t) hM (mul_nonneg hε.le (norm_nonneg _)) hs

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.coefficientCLM
#print axioms Cusp.LocalConstruction.coefficientCLM_hasDerivAt
