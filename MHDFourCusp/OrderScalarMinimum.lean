import MHDFourCusp.OrderScalarShape

/-!
# The unique nondegenerate minimum of the unit slope
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Filter Set Topology
open scoped ContDiff

theorem affine_second {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (b c a : ℝ) :
    deriv (deriv (fun x => b * f (c * (x-a)))) a = b * c^2 * deriv (deriv f) 0 := by
  obtain ⟨hd,h₁⟩ := contDiff_infty_iff_deriv.mp hf
  have hc (x : ℝ) : HasDerivAt (fun z => c * (z-a)) c x := by
    simpa only [mul_one] using (((hasDerivAt_id' x).sub_const a).const_mul c)
  have h : deriv (fun x => b * f (c * (x-a))) =
      fun x => b * (deriv f (c * (x-a)) * c) := by
    funext x
    exact (((hd _).hasDerivAt.comp x (hc x)).const_mul b).deriv
  rw [h]
  refine Eq.trans ((((h₁.differentiable (by simp) _).hasDerivAt.comp a
    (hc a)).mul_const c).const_mul b).deriv ?_
  rw [sub_self,mul_zero]
  ring

theorem slope_zero : slope 0 = -1 := by
  have h : peak 2 = 0 := peak_out (by norm_num)
  simp [slope,peak_even,peak_zero,h]

theorem slope_strict {t : ℝ} (h : t ≠ 0) : -1 < slope t := by
  have h₁ := peak_lt (show 100*t ≠ 0 by exact mul_ne_zero (by norm_num) h)
  unfold slope
  linarith only [h₁,peak_nonneg (4*t-2),peak_nonneg (4*t+2)]

theorem slope_range (t : ℝ) : -1 ≤ slope t ∧ slope t ≤ 1/50 := by
  constructor
  · rcases eq_or_ne t 0 with rfl|h
    · exact slope_zero.ge
    · exact (slope_strict h).le
  unfold slope
  by_cases h : 0 ≤ t
  · rw [peak_out (t := 4*t+2) (by linarith [le_abs_self (4*t+2)])]
    linarith only [peak_le (4*t-2),peak_nonneg (100*t)]
  rw [peak_out (t := 4*t-2) (by linarith [neg_le_abs (4*t-2)])]
  linarith only [peak_le (4*t+2),peak_nonneg (100*t)]

theorem slope_curvature : deriv (deriv slope) 0 = 20000 := by
  have hp := origin_pos
  have eq : slope =ᶠ[𝓝 0] fun t => -(Bump.ψ 0)⁻¹ * Bump.ψ (100 * (t-0)) := by
    filter_upwards [Ioo_mem_nhds (show -(1/4:ℝ) < 0 by norm_num)
      (show (0:ℝ) < 1/4 by norm_num)] with t ht
    rw [slope,peak_out (t := 4*t-2) (by linarith [neg_le_abs (4*t-2),ht.2]),
      peak_out (t := 4*t+2) (by linarith [le_abs_self (4*t+2),ht.1]),peak]
    ring
  rw [eq.deriv.deriv.eq_of_nhds,affine_second Bump.smooth,
    (Bump.curvature (x := 0) (by norm_num)).deriv]
  field_simp
  ring

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.affine_second
#print axioms MHDFourCusp.MHD.General.Prescribed.slope_zero
#print axioms MHDFourCusp.MHD.General.Prescribed.slope_strict
#print axioms MHDFourCusp.MHD.General.Prescribed.slope_range
#print axioms MHDFourCusp.MHD.General.Prescribed.slope_curvature
