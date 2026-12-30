import MHDFourCusp.TiltedTopSpeed
import MHDFourCusp.TiltedClockCount

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Frame tilted)

theorem frame_M_metric_symm (f : Frame) (hu : f.U ∈ Ω) (z w : State) :
    metric f.U (f.M z) w = metric f.U (f.M w) z := by
  have adj (j : Fin 3) : metric f.U (symbol j f.U z) w =
      metric f.U (symbol j f.U w) z :=
    (symbol_adj j hu z w).trans (metric_comm f.U z _)
  simp only [Frame.M,Frame.A,tilted,longitudinal,transverse,
    ContinuousLinearMap.sub_apply,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
    map_sub,map_sum,map_smul,smul_eq_mul,adj,metric_comm f.U z w]

/-- The same MHD cone that bounds the spatial matrix bounds the
eigenvalue slope, so the C_i metric bounds need no new compact envelope. -/
theorem actual_clock_d_bound (q : Chart) (x : Point)
    (hv : q.Valid x) (i : Fin 2) :
    |(q.frame x).d i| ≤ |q.U x (v i.succ)| + ConeSpeed.speed (q.U x) := by
  let f := q.frame x
  have hu : f.U ∈ Ω := hv.ambient
  have hR : f.R ≠ 0 := by
    intro hz
    have h := hv.base.normalized
    change f.ℓ f.R = 1 at h
    rw [hz,map_zero] at h
    norm_num at h
  have hp := metric_pos hu f.R hR
  have hpol : f.M (f.RK i) = f.C i f.R := (hv.slope i).2
  have hk : f.M f.R = 0 := hv.base.eigen
  have hpair : metric f.U (f.C i f.R) f.R = 0 := by
    rw [← hpol,frame_M_metric_symm f hu,hk,map_zero,ContinuousLinearMap.zero_apply]
  have hzero : metric f.U (symbol i.succ f.U f.R) f.R +
      f.d i * metric f.U f.R f.R = 0 := by
    simpa only [Frame.C,Frame.D,transverse,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,
      map_add,map_smul,smul_eq_mul] using hpair
  have he : f.d i * metric f.U f.R f.R =
      -metric f.U (symbol i.succ f.U f.R) f.R := by linarith only [hzero]
  have ha := congrArg abs he
  rw [abs_mul,abs_of_pos hp,abs_neg] at ha
  apply (mul_le_mul_right hp).mp
  rw [ha]
  exact ConeSpeed.symbol_bound i.succ hu f.R

end MHDFourCusp.MHD.PressureWord.Recovery.Product
