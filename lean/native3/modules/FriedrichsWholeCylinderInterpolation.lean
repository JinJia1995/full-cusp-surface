import FriedrichsFluxIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X]
  {μ : Measure X} [SFinite μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Integration by parts for an L² function and its two L² derivatives
along a measure-preserving translation flow. No support or boundary premise. -/
theorem directional_interpolation
    (T : ℝ → X ≃ᵐ X) (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hTm : Measurable (fun p : X × ℝ => T p.2 p.1))
    (u v w : X → E) (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) (hw : MemLp w 2 μ)
    (hm : Measurable (fun x => ⟪v x, v x⟫_ℝ + ⟪u x, w x⟫_ℝ))
    (hc : ∀ x, Continuous (fun t => ⟪v (T t x), v (T t x)⟫_ℝ +
      ⟪u (T t x), w (T t x)⟫_ℝ))
    (hd₁ : ∀ x t, HasDerivAt (fun s => u (T s x)) (v (T t x)) t)
    (hd₂ : ∀ x t, HasDerivAt (fun s => v (T s x)) (w (T t x)) t) :
    ‖hv.toLp v‖ ^ 2 ≤ ‖hu.toLp u‖ * ‖hw.toLp w‖ := by
  classical
  let U := hu.toLp u
  let W := hw.toLp w
  have Hi (a b : X → E) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      Integrable (fun x => ⟪a x, b x⟫_ℝ) μ := by
    apply Integrable.congr (L2.integrable_inner (ha.toLp a) (hb.toLp b))
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hax hbx
    rw [hax, hbx]
  have Hii (a b : X → E) (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
      (∫ x, ⟪a x, b x⟫_ℝ ∂μ) = ⟪ha.toLp a, hb.toLp b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x hax hbx
    rw [hax, hbx]
  have heq := integral_directional_eq_zero T hT hTm
    (fun x => ⟪u x, v x⟫_ℝ) _ (Hi u v hu hv)
    ((Hi v v hv hv).add (Hi u w hu hw)) hm hc
    (fun x t => by simpa only [add_comm] using (hd₁ x t).inner ℝ (hd₂ x t))
  simp only [Pi.add_apply] at heq
  rw [integral_add (Hi v v hv hv) (Hi u w hu hw), Hii v v hv hv,
    Hii u w hu hw, real_inner_self_eq_norm_sq] at heq
  have hbound := abs_real_inner_le_norm U W
  change |⟪hu.toLp u, hw.toLp w⟫_ℝ| ≤ ‖hu.toLp u‖ * ‖hw.toLp w‖ at hbound
  linarith [neg_abs_le (⟪hu.toLp u, hw.toLp w⟫_ℝ)]

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.directional_interpolation
