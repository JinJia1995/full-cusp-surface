import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
namespace Cusp.LocalConstruction
open MeasureTheory
noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def coefficientMemLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) (u : Lp E 2 μ) :
    MemLp (fun x => A x (u x)) 2 μ :=
  (Lp.memLp u).of_le_mul
    ((ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
        hA (Lp.aestronglyMeasurable u))
    (hK.mono fun x hx => ((A x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))

def coefficientLp (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) (u : Lp E 2 μ) : Lp E 2 μ :=
  (coefficientMemLp A hA hK u).toLp _

theorem coefficientLp_ae (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) (u : Lp E 2 μ) :
    ⇑(coefficientLp A hA hK u) =ᵐ[μ] fun x => A x (u x) :=
  (coefficientMemLp A hA hK u).coeFn_toLp

theorem coefficientLp_norm (A : X → E →L[ℝ] E) (hA : AEStronglyMeasurable A μ)
    {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) (u : Lp E 2 μ) :
    ‖coefficientLp A hA hK u‖ ≤ K * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientLp_ae A hA hK u, hK] with x hx h
  rw [hx]
  exact ((A x).le_opNorm (u x)).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

theorem coefficientLp_sub_le (A B : X → E →L[ℝ] E)
    (hA : AEStronglyMeasurable A μ) (hB : AEStronglyMeasurable B μ)
    {K L M : ℝ} (hK : ∀ᵐ x ∂μ, ‖A x‖ ≤ K) (hL : ∀ᵐ x ∂μ, ‖B x‖ ≤ L)
    (hM : ∀ᵐ x ∂μ, ‖A x - B x‖ ≤ M) (u v : Lp E 2 μ) :
    ‖coefficientLp A hA hK u - coefficientLp B hB hL v‖ ≤ K * ‖u-v‖ + M * ‖v‖ := by
  let P := coefficientLp A hA hK (u-v)
  let Q := coefficientLp (A-B) (hA.sub hB) hM v
  have he : coefficientLp A hA hK u - coefficientLp B hB hL v = P + Q := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (coefficientLp A hA hK u) (coefficientLp B hB hL v),
      Lp.coeFn_add P Q, coefficientLp_ae A hA hK u, coefficientLp_ae B hB hL v,
      coefficientLp_ae A hA hK (u-v), coefficientLp_ae (A-B) (hA.sub hB) hM v,
      Lp.coeFn_sub u v] with x hx hy hu hv hp hq hd
    rw [hx, hy]
    simp only [Pi.sub_apply, Pi.add_apply]
    rw [hu, hv, show P x = A x ((u-v) x) from hp,
      show Q x = (A x - B x) (v x) from hq]
    rw [hd]
    simp only [Pi.sub_apply, Pi.add_apply, map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  exact (norm_add_le P Q).trans (add_le_add (coefficientLp_norm A hA hK (u-v))
    (coefficientLp_norm (A-B) (hA.sub hB) hM v))
end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.coefficientLp_sub_le
