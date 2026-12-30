import MHDFourCusp.CubeTrace

/-!
# Dividing a higher-order error by the real cube root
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

def cubeQuotient (f : ℝ → E) (x t : ℝ) : E :=
  (signedRealCubeRoot t)⁻¹ • (f (x+t)-f x)

theorem root_norm (t : ℝ) : ‖signedRealCubeRoot t‖ = |t|^((1:ℝ)/3) := by
  rw [Real.norm_eq_abs,signedRealCubeRoot]
  split_ifs with h
  · rw [abs_neg,abs_of_neg h,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr h.le) _)]
  · rw [abs_of_nonneg (le_of_not_gt h),abs_of_nonneg (Real.rpow_nonneg (le_of_not_gt h) _)]

theorem root_ne {t : ℝ} (h : t ≠ 0) : signedRealCubeRoot t ≠ 0 := by
  intro hz
  have e := CubeTrace.cube t
  rw [hz,zero_pow (by decide : 3 ≠ 0)] at e
  exact h e.symm

theorem higher_power_limit (hq : 1/3 < q)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ‖f t‖ ≤ C * |t|^q) :
    Tendsto (fun t => (signedRealCubeRoot t)⁻¹ • f t) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hp : 0 < q-1/3 := sub_pos.mpr hq
  have ht : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [id_eq,abs_zero] using
      (continuous_id.abs.continuousWithinAt (x := (0 : ℝ)) (s := {0}ᶜ)).tendsto
  have hzero : Tendsto (fun t : ℝ => C * |t|^(q-1/3)) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne',mul_zero] using
      (ht.rpow_const (Or.inr hp.le)).const_mul C
  refine squeeze_zero_norm' ?_ hzero
  filter_upwards [eventually_mem_nhdsWithin,h] with t ne bound
  have p : 0 < |t| := abs_pos.mpr ne
  rw [norm_smul,norm_inv,root_norm,inv_mul_le_iff₀ (Real.rpow_pos_of_pos p _),
    mul_left_comm,← Real.rpow_add p,show 1/3+(q-1/3) = q by ring]
  exact bound

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.root_norm
#print axioms MHDFourCusp.MHD.General.Comparison.root_ne
#print axioms MHDFourCusp.MHD.General.Comparison.higher_power_limit
