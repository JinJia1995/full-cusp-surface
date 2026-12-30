import MHDFourCusp.TiltedMetricPolar
import MHDFourCusp.TiltedClockCount

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Frame)

def metricLength (U u : State) : ℝ := Real.sqrt (metric U u u)

theorem metric_abs_pair (q : Chart) (x : Point) (hv : q.Valid x) (u z : State) :
    |metric (q.U x) u z| ≤ metricLength (q.U x) u * metricLength (q.U x) z := by
  simpa only [metricLength,one_mul] using
    metric_polar_bound (metric (q.U x)) (metric (q.U x)) 1
      (metric_comm _) (metric_comm _) (metric_pos hv.ambient)
      (fun w => by rw [one_mul, abs_of_nonneg (ConeSpeed.metric_nonneg hv.ambient w)]) u z

/-- The companion image is paired with the same pulled word. Only the
projector length bound remains an input; the transverse constant comes
from the actual MHD cone bound, not an auxiliary abstract operator. -/
theorem actual_clock_companion_loss (q : Chart) (x : Point) (hv : q.Valid x)
    (a : Fin 2 → ℝ) (B : Fin 2 → State) (Z : State) (P : State →L[ℝ] State)
    (K b : ℝ) (hK : 0 ≤ K)
    (hB : ∀ i, metricLength (q.U x) (B i) ≤ b)
    (hP : ∀ u, metricLength (q.U x) (P u) ≤ K * metricLength (q.U x) u)
    (hSpeed : ∀ i : Fin 2, |q.U x (v i.succ)| + ConeSpeed.speed (q.U x) ≤ 7/4) :
    |metric (q.U x) (∑ i, a i • B i)
      (P Z - ∑ i, (q.frame x).C i (P (B i)))| ≤
    (∑ i, |a i|) * b * (K * metricLength (q.U x) Z + (7*K) * b) := by
  let A := metric (q.U x)
  let N := metricLength (q.U x)
  let F := (q.frame x).C
  let H := P Z - ∑ i, F i (P (B i))
  have hN (u : State) : 0 ≤ N u := Real.sqrt_nonneg _
  have hb : 0 ≤ b := (hN (B 0)).trans (hB 0)
  have hKZ : 0 ≤ K * N Z := mul_nonneg hK (hN Z)
  have hMain (i : Fin 2) : |A (B i) (P Z)| ≤ b * (K * N Z) :=
    (metric_abs_pair q x hv (B i) (P Z)).trans
      (mul_le_mul (hB i) (hP Z) (hN _) hb)
  have hC (i j : Fin 2) : |A (B i) (F j (P (B j)))| ≤ (7/2 : ℝ) * (K*b) * b := by
    rw [metric_comm (q.U x) (B i) (F j (P (B j)))]
    have h₁ : N (P (B j)) ≤ K*b :=
      (hP (B j)).trans (mul_le_mul_of_nonneg_left (hB j) hK)
    exact (actual_clock_C_pair q x hv j (P (B j)) (B i) (hSpeed j)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (hB i) (hN _)
        (mul_nonneg (by norm_num) (mul_nonneg hK hb)))
  have hH (i : Fin 2) : |A (B i) H| ≤ b * (K * N Z + (7*K)*b) := by
    unfold H
    rw [map_sub,Fin.sum_univ_two,map_add]
    calc
      _ ≤ |A (B i) (P Z)| + |A (B i) (F 0 (P (B 0))) + A (B i) (F 1 (P (B 1)))| :=
        abs_sub _ _
      _ ≤ |A (B i) (P Z)| + (|A (B i) (F 0 (P (B 0)))| + |A (B i) (F 1 (P (B 1)))|) :=
        add_le_add_left (abs_add_le _ _) _
      _ ≤ b * (K*N Z) + ((7/2 : ℝ)*(K*b)*b + (7/2 : ℝ)*(K*b)*b) :=
        add_le_add (hMain i) (add_le_add (hC i 0) (hC i 1))
      _ = _ := by ring
  change |A (∑ i, a i • B i) H| ≤ _
  simp only [Fin.sum_univ_two,map_add,map_smul,
    ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  calc
    _ ≤ |a 0 * A (B 0) H| + |a 1 * A (B 1) H| := abs_add_le _ _
    _ ≤ |a 0| * (b * (K * N Z + (7*K)*b)) + |a 1| * (b * (K * N Z + (7*K)*b)) := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (hH 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (hH 1) (abs_nonneg _))
    _ = _ := by ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
