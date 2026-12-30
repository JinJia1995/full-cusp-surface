import MHDFourCusp.TiltedMetricPair

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Frame)

theorem metric_polar_bound (A B : LocalEnergy.Form State) (K : ℝ)
    (ha : ∀ u v, A u v = A v u) (hb : ∀ u v, B u v = B v u)
    (hp : ∀ u : State, u ≠ 0 → 0 < A u u)
    (hD : ∀ u, |B u u| ≤ K * A u u) (u v : State) :
    |B u v| ≤ K * Real.sqrt (A u u) * Real.sqrt (A v v) := by
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  have hsum (x y : State) : |B x y| ≤ K * (A x x + A y y) / 2 := by
    have hd : B (x + y) (x + y) - B (x - y) (x - y) = 4 * B x y := by
      simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,hb y x]
      ring
    have hs : A (x + y) (x + y) + A (x - y) (x - y) = 2 * (A x x + A y y) := by
      simp only [map_add,map_sub,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
      ring
    have hh := (abs_sub _ _).trans (add_le_add (hD (x+y)) (hD (x-y)))
    rw [hd,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),← mul_add,hs] at hh
    linarith
  let a := Real.sqrt (A u u)
  let b := Real.sqrt (A v v)
  have ha0 : 0 < a := Real.sqrt_pos.2 (hp u hu)
  have hb0 : 0 < b := Real.sqrt_pos.2 (hp v hv)
  have haa : a^2 = A u u := Real.sq_sqrt (hp u hu).le
  have hbb : b^2 = A v v := Real.sq_sqrt (hp v hv).le
  have h := hsum (b • u) (a • v)
  simp only [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,abs_mul,
    abs_of_pos ha0,abs_of_pos hb0,← haa,← hbb] at h
  have h' : (a*b)*|B u v| ≤ (a*b)*(K*a*b) := by
    calc
      _ = a * (b * |B u v|) := by ring
      _ ≤ K * (b * (b * a^2) + a * (a * b^2)) / 2 := h
      _ = _ := by ring
  exact (mul_le_mul_left (mul_pos ha0 hb0)).mp h'

theorem actual_clock_C_pair (q : Chart) (x : Point) (hv : q.Valid x)
    (i : Fin 2) (u z : State)
    (hSpeed : |q.U x (v i.succ)| + ConeSpeed.speed (q.U x) ≤ 7/4) :
    |metric (q.U x) ((q.frame x).C i u) z| ≤
      (7/2 : ℝ) * Real.sqrt (metric (q.U x) u u) * Real.sqrt (metric (q.U x) z z) := by
  let A := metric (q.U x)
  let B := A.comp ((q.frame x).C i)
  have hs (u z : State) : B u z = B z u := by
    have h := (symbol_adj i.succ hv.ambient u z).trans (metric_comm (q.U x) u _)
    change metric (q.U x) ((q.frame x).C i u) z =
      metric (q.U x) ((q.frame x).C i z) u
    simp only [Frame.C,Frame.D,transverse,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,map_add,map_smul,smul_eq_mul]
    change metric (q.U x) (symbol i.succ (q.frame x).U u) z =
      metric (q.U x) (symbol i.succ (q.frame x).U z) u at h
    rw [h,metric_comm (q.U x) u z]
  exact metric_polar_bound A B (7/2) (metric_comm _) hs (metric_pos hv.ambient)
    (actual_clock_C_square q x hv i · hSpeed) u z

end MHDFourCusp.MHD.PressureWord.Recovery.Product
