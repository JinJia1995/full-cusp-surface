import MHDFourCusp.FieldTail

/-!
# Integration along a crossing ray of either orientation
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MeasureTheory
variable {V : ℝ → ℝ} {q b δ : ℝ}

def rayMap (q : ℝ) {δ : ℝ} (hδ : δ ≠ 0) : ℝ ≃ₜ ℝ :=
  (Homeomorph.mulLeft₀ δ hδ).trans (Homeomorph.addLeft q)

theorem Shape.ray_integrable (h : Shape V q) (hδ : δ ≠ 0) :
    Integrable (fun x => deriv V (q+δ*x)) volume :=
  (h.slope_continuous.comp (rayMap q hδ).continuous).integrable_of_hasCompactSupport
    (h.compact.deriv.comp_homeomorph (rayMap q hδ))

theorem Shape.oriented (h : Shape V q) (hδ : δ ≠ 0) :
    (∫ x in Ioi (0:ℝ), deriv V (q+δ*x)) = -V q / δ := by
  have d (x : ℝ) : HasDerivAt (fun t => V (q+δ*t)) (δ*deriv V (q+δ*x)) x := by
    have e := (h.smooth.differentiable (by simp) (q+δ*x)).hasDerivAt.comp x
      (((hasDerivAt_id' x).const_mul δ).const_add q)
    simpa only [mul_one,mul_comm δ (deriv V _)] using e
  have hd : Tendsto (fun t => V (q+δ*t)) atTop (𝓝 0) :=
    decay (h.compact.comp_homeomorph (rayMap q hδ))
  have e := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => d x)
    (((h.ray_integrable hδ).const_mul δ).integrableOn) hd
  rw [integral_const_mul,mul_zero,add_zero,zero_sub] at e
  rw [eq_div_iff hδ,mul_comm,e]

theorem abs_ray (V : ℝ → ℝ) (q : ℝ) (hδ : 0 < δ) :
    (∫ x in Ioi (0:ℝ), |deriv V (q+δ*x)|) = tail V q / δ := by
  have add := (measurePreserving_add_left volume q).setIntegral_preimage_emb
    (Homeomorph.addLeft q).measurableEmbedding (fun x => |deriv V x|) (Ioi q)
  have he : (fun x => q+x) ⁻¹' Ioi q = Ioi (0:ℝ) := by ext; simp
  rw [he] at add
  rw [integral_comp_mul_left_Ioi (fun x => |deriv V (q+x)|) 0 hδ,
    mul_zero,smul_eq_mul,add,tail,div_eq_mul_inv,mul_comm]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.ray_integrable
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.oriented
#print axioms MHDFourCusp.MHD.General.SingleBump.abs_ray
