import MHDFourCusp.TiltedMetricSlope

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Frame)

theorem actual_clock_C_square (q : Chart) (x : Point)
    (hv : q.Valid x) (i : Fin 2) (z : State)
    (hSpeed : |q.U x (v i.succ)| + ConeSpeed.speed (q.U x) ≤ 7/4) :
    |metric (q.U x) ((q.frame x).C i z) z| ≤ (7/2 : ℝ) * metric (q.U x) z z := by
  let f := q.frame x
  have hm := ConeSpeed.metric_nonneg hv.ambient z
  have hd := (actual_clock_d_bound q x hv i).trans hSpeed
  have hD := (ConeSpeed.symbol_bound i.succ hv.ambient z).trans
    (mul_le_mul_of_nonneg_right hSpeed hm)
  change |metric (q.U x) (f.C i z) z| ≤ _
  have he : metric (q.U x) (f.C i z) z =
      metric (q.U x) (symbol i.succ (q.U x) z) z + f.d i * metric (q.U x) z z := by
    simp only [Frame.C,Frame.D,transverse,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_add,map_smul,smul_eq_mul]
    rfl
  rw [he]
  calc
    _ ≤ |metric (q.U x) (symbol i.succ (q.U x) z) z| +
        |f.d i * metric (q.U x) z z| := abs_add_le _ _
    _ ≤ (7/4 : ℝ) * metric (q.U x) z z + (7/4 : ℝ) * metric (q.U x) z z := by
      rw [abs_mul,abs_of_nonneg hm]
      exact add_le_add hD (mul_le_mul_of_nonneg_right hd hm)
    _ = _ := by ring

theorem clock_companion_pair_sum (U : State) (c : TimeCoeff) (a : Fin 2 → ℝ)
    (h : TimeData) (B : Fin 2 → State)
    (hV : c.ℓ c.V = 0) (hw : ∀ i, c.ℓ (h.w i) = 0)
    (hr : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    (∑ i, metric U (B i) (Coupling.imageB c (explicitJTimeFine c (clockInput a h)) i)) =
      metric U (∑ i, a i • B i) (c.P (c.Z h) - clockT c (c.Y h)) := by
  let H := c.P (c.Z h) - clockT c (c.Y h)
  have him := (clockRaw_images c a h hV hw hr).2
  simp only [him, map_smul, map_sum, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
