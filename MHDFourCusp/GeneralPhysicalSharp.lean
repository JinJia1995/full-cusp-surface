import MHDFourCusp.GeneralPhysicalCube

/-!
# Optimality and failure of differentiability at a nonzero cube-root coefficient
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Set Filter Topology
open CubeTrace (signedRealCubeRoot)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q C x : ℝ} {f : ℝ → E} {v : E}

theorem cube_limit
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖f (x+t)-f x-signedRealCubeRoot t • v‖ ≤ C * |t|^((2:ℝ)/3)) :
    Tendsto (cubeQuotient f x) (𝓝[≠] (0 : ℝ)) (𝓝 v) := by
  have he := higher_power_limit (f := fun t => f (x+t)-f x-signedRealCubeRoot t • v)
    (by norm_num : (1:ℝ)/3 < 2/3) h
  have H := he.add_const v
  rw [zero_add] at H
  apply H.congr'
  filter_upwards [eventually_mem_nhdsWithin] with t ht
  rw [smul_sub,inv_smul_smul₀ (root_ne ht),sub_add_cancel]
  rfl

theorem cube_size (hv : v ≠ 0) (hl : Tendsto (cubeQuotient f x) (𝓝[≠] (0 : ℝ)) (𝓝 v)) :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ),
      ‖v‖/2 * |t|^((1:ℝ)/3) < ‖f (x+t)-f x‖ ∧
      ‖f (x+t)-f x‖ < 2*‖v‖ * |t|^((1:ℝ)/3) := by
  have pos := norm_pos_iff.mpr hv
  have H := hl.norm.eventually (Ioo_mem_nhds (half_lt_self pos) (by linarith : ‖v‖ < 2*‖v‖))
  filter_upwards [eventually_mem_nhdsWithin,H] with t ht hh
  have p : 0 < |t|^((1:ℝ)/3) := Real.rpow_pos_of_pos (abs_pos.mpr ht) _
  rw [cubeQuotient,norm_smul,norm_inv,root_norm,
    lt_inv_mul_iff₀ p,inv_mul_lt_iff₀ p] at hh
  rw [mul_comm (‖v‖/2),mul_comm (2*‖v‖)]
  exact hh

theorem cube_not_holder (hv : v ≠ 0)
    (hl : Tendsto (cubeQuotient f x) (𝓝[≠] (0 : ℝ)) (𝓝 v))
    (hq : 1/3 < q) (K : ℝ) :
    ¬ ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖f (x+t)-f x‖ ≤ K * |t|^q := by
  intro H
  exact hv (tendsto_nhds_unique hl (higher_power_limit (f := fun t => f (x+t)-f x) hq H))

theorem cube_not_differentiable (hv : v ≠ 0)
    (hl : Tendsto (cubeQuotient f x) (𝓝[≠] (0 : ℝ)) (𝓝 v)) :
    ¬ DifferentiableAt ℝ f x := by
  intro hd
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp hd.hasDerivAt).norm
  apply cube_not_holder hv hl (by norm_num : (1:ℝ)/3 < 1) (‖deriv f x‖+1)
  filter_upwards [eventually_mem_nhdsWithin,lim.eventually (gt_mem_nhds (lt_add_one _))]
    with t ht bound
  rw [norm_smul,norm_inv,Real.norm_eq_abs,inv_mul_lt_iff₀ (abs_pos.mpr ht)] at bound
  rw [Real.rpow_one,mul_comm]
  exact bound.le

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.cube_limit
#print axioms MHDFourCusp.MHD.General.Comparison.cube_size
#print axioms MHDFourCusp.MHD.General.Comparison.cube_not_holder
#print axioms MHDFourCusp.MHD.General.Comparison.cube_not_differentiable
