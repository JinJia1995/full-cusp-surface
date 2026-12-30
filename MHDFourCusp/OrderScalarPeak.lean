import MHDFourCusp.Bump
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A smooth unit peak and its odd primitive
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Filter Set Topology
open scoped ContDiff

def peak (t : ℝ) := Bump.ψ t / Bump.ψ 0

theorem peak_smooth : ContDiff ℝ ∞ peak := Bump.smooth.div_const _

theorem origin_pos : 0 < Bump.ψ 0 := Bump.positive (by norm_num)

theorem peak_zero : peak 0 = 1 := div_self origin_pos.ne'

theorem peak_out {t : ℝ} (h : 1 ≤ |t|) : peak t = 0 := by
  rw [peak,Bump.outside h,_root_.zero_div]

theorem peak_nonneg (t : ℝ) : 0 ≤ peak t := by
  rcases lt_or_ge |t| 1 with h|h
  · exact (div_pos (Bump.positive h) origin_pos).le
  exact (peak_out h).ge

theorem peak_lt {t : ℝ} (h : t ≠ 0) : peak t < 1 := by
  rcases lt_or_ge |t| 1 with h₁|h₁
  · rw [peak,div_lt_one origin_pos,Bump.inside h₁,Bump.inside (by norm_num),Real.exp_lt_exp]
    have ht : 0 < 1 - t^2 := by nlinarith [sq_abs t,abs_nonneg t]
    norm_num
    rw [div_lt_iff₀ ht]
    linarith only [sq_pos_of_ne_zero h]
  rw [peak_out h₁]
  norm_num

theorem peak_le (t : ℝ) : peak t ≤ 1 := by
  rcases eq_or_ne t 0 with h|h
  · exact h.symm ▸ peak_zero.le
  exact (peak_lt h).le

theorem peak_even (t : ℝ) : peak (-t) = peak t := by simp [peak,Bump.even]

def integralPeak (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, peak s

theorem integralPeak_deriv (t : ℝ) : HasDerivAt integralPeak (peak t) t :=
  intervalIntegral.integral_hasDerivAt_right (peak_smooth.continuous.intervalIntegrable 0 t)
    (peak_smooth.continuous.stronglyMeasurableAtFilter _ _) peak_smooth.continuous.continuousAt

theorem integralPeak_smooth : ContDiff ℝ ∞ integralPeak := by
  rw [contDiff_infty_iff_deriv, show deriv integralPeak = peak from
    funext fun t => (integralPeak_deriv t).deriv]
  exact ⟨fun t => (integralPeak_deriv t).differentiableAt,peak_smooth⟩

theorem integralPeak_odd (t : ℝ) : integralPeak (-t) = -integralPeak t := by
  unfold integralPeak
  have h := intervalIntegral.integral_comp_neg (a := t) (b := 0) peak
  rw [neg_zero] at h
  rw [← h]
  simp_rw [peak_even]
  exact intervalIntegral.integral_symm _ _

theorem integralPeak_flat {t : ℝ} (h : 1 ≤ t) : integralPeak t = integralPeak 1 := by
  have he : ∫ z in (1:ℝ)..t, peak z = 0 := by
    rw [← intervalIntegral.integral_zero (a := (1:ℝ)) (b := t) (μ := MeasureTheory.volume)]
    apply intervalIntegral.integral_congr
    intro z hz
    rw [Set.uIcc_of_le h] at hz
    exact peak_out (hz.1.trans (le_abs_self _))
  have e := intervalIntegral.integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (peak_smooth.continuous.intervalIntegrable 0 1) (peak_smooth.continuous.intervalIntegrable 1 t)
  rw [he,add_zero] at e
  exact e.symm

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.peak_smooth
#print axioms MHDFourCusp.MHD.General.Prescribed.origin_pos
#print axioms MHDFourCusp.MHD.General.Prescribed.peak_zero
#print axioms MHDFourCusp.MHD.General.Prescribed.peak_out
#print axioms MHDFourCusp.MHD.General.Prescribed.peak_nonneg
#print axioms MHDFourCusp.MHD.General.Prescribed.peak_lt
#print axioms MHDFourCusp.MHD.General.Prescribed.peak_le
#print axioms MHDFourCusp.MHD.General.Prescribed.peak_even
#print axioms MHDFourCusp.MHD.General.Prescribed.integralPeak_deriv
#print axioms MHDFourCusp.MHD.General.Prescribed.integralPeak_smooth
#print axioms MHDFourCusp.MHD.General.Prescribed.integralPeak_odd
#print axioms MHDFourCusp.MHD.General.Prescribed.integralPeak_flat
