import MHDFourCusp.OrderScalarPeak

/-!
# An odd compactly supported profile with an asymmetric slope range
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Filter Set Topology
open scoped ContDiff

/-- The slope g of Section 7, with central width 1/100. -/
def slope (t : ℝ) := -peak (100*t) + (peak (4*t-2)+peak (4*t+2))/50

def shape (t : ℝ) := -integralPeak (100*t)/100 +
  (integralPeak (4*t-2)+integralPeak (4*t+2))/200

theorem shape_odd (t : ℝ) : shape (-t) = -shape t := by
  have h₁ : 4*(-t)-2 = -(4*t+2) := by ring
  have h₂ : 4*(-t)+2 = -(4*t-2) := by ring
  simp only [shape,h₁,h₂,show 100*(-t) = -(100*t) by ring,integralPeak_odd]
  ring

theorem shape_zero : shape 0 = 0 := by
  have h := shape_odd 0
  rw [neg_zero] at h
  linarith

theorem shape_right {t : ℝ} (h : 3/4 ≤ t) : shape t = 0 := by
  rw [shape,integralPeak_flat (by linarith : 1 ≤ 100*t),
    integralPeak_flat (by linarith : 1 ≤ 4*t-2),integralPeak_flat (by linarith : 1 ≤ 4*t+2)]
  ring

theorem shape_out {t : ℝ} (h : 3/4 ≤ |t|) : shape t = 0 := by
  rcases le_abs.mp h with he|he
  · exact shape_right he
  have ho := shape_right (t := -t) (by linarith)
  rw [shape_odd] at ho
  exact neg_eq_zero.mp ho

theorem shape_deriv (t : ℝ) : HasDerivAt shape (slope t) t := by
  have a := (integralPeak_deriv (100*t)).comp t ((hasDerivAt_id' t).const_mul 100)
  have b := (integralPeak_deriv (4*t-2)).comp t
    (((hasDerivAt_id' t).const_mul 4).sub_const 2)
  have c := (integralPeak_deriv (4*t+2)).comp t
    (((hasDerivAt_id' t).const_mul 4).add_const 2)
  convert (a.neg.div_const 100).add ((b.add c).div_const 200) using 1
  unfold slope
  ring

theorem slope_smooth : ContDiff ℝ ∞ slope := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ => 4*x) := contDiff_const.mul contDiff_id
  exact (peak_smooth.comp (contDiff_const.mul contDiff_id)).neg.add
    (((peak_smooth.comp (hc.sub contDiff_const)).add
       (peak_smooth.comp (hc.add contDiff_const))).div_const _)

theorem shape_smooth : ContDiff ℝ ∞ shape := by
  rw [contDiff_infty_iff_deriv, show deriv shape = slope from funext fun t => (shape_deriv t).deriv]
  exact ⟨fun t => (shape_deriv t).differentiableAt,slope_smooth⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.shape_odd
#print axioms MHDFourCusp.MHD.General.Prescribed.shape_zero
#print axioms MHDFourCusp.MHD.General.Prescribed.shape_right
#print axioms MHDFourCusp.MHD.General.Prescribed.shape_out
#print axioms MHDFourCusp.MHD.General.Prescribed.shape_deriv
#print axioms MHDFourCusp.MHD.General.Prescribed.slope_smooth
#print axioms MHDFourCusp.MHD.General.Prescribed.shape_smooth
