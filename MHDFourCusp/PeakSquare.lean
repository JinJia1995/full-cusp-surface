import MHDFourCusp.PeakTaylor

/-!
# A quadratic comparison for the perturbed minimum
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {t x z A B C k M g : ℝ}

def loss (k A B : ℝ) := B - A^2 / (2*k)
def trial (k A t : ℝ) := -(A/k)*t

theorem complete_square (hk : 0 < k) (A B t x : ℝ) :
    k/2*x^2 + A*t*x + B*t^2 =
      loss k A B * t^2 + k/2*(x-trial k A t)^2 := by
  rw [loss,trial]
  field_simp
  ring

theorem shift_bound (hk : 0 < k) (ht : 0 ≤ t) (h : k/4*x^2 + A*t*x ≤ 0) :
    |x| ≤ (4 * |A|/k)*t := by
  rcases eq_or_ne x 0 with hx|hx
  · rw [hx,abs_zero]; positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hk]
  apply le_of_mul_le_mul_right _ (abs_pos.mpr hx)
  have e : -(A*t*x) ≤ |A| * t * |x| := by
    simpa only [abs_mul,abs_of_nonneg ht] using neg_le_abs (A*t*x)
  rw [show |x| * k * |x| = k*x^2 by rw [mul_right_comm,← sq,sq_abs,mul_comm]]
  linarith only [e,h]

theorem compare_min (hk : 0 < k) (ht : 0 ≤ t) (hc : 0 < C)
    (local_x : k/4*x^2 ≤ g+M)
    (low : |g - (-M + k/2*x^2)| ≤ C * |x|^3)
    (high : |z - (-M + k/2*(trial k A t)^2)| ≤ C * |trial k A t|^3)
    (edge : g + A*t*x ≤ -M)
    (test : g + A*t*x ≤ z + A*t*trial k A t) (B : ℝ) :
    |x| ≤ (4 * |A|/k)*t ∧
    |g + A*t*x + B*t^2 + M - loss k A B * t^2| ≤ C*(4 * |A|/k)^3*t^3 := by
  have dx := shift_bound hk ht (by linarith only [local_x,edge] : k/4*x^2 + A*t*x ≤ 0)
  have dy : |trial k A t| ≤ (4 * |A|/k)*t := by
    rw [trial,abs_mul,abs_neg,abs_div,abs_of_pos hk,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      (by linarith only [abs_nonneg A]) hk.le) ht
  have fee (v : ℝ) (h : |v| ≤ (4 * |A|/k)*t) :
      C * |v|^3 ≤ C*(4 * |A|/k)^3*t^3 := by
    rw [mul_assoc C,← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) hc.le
  have e := complete_square hk A B t (trial k A t)
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero] at e
  refine ⟨dx,abs_le.mpr ⟨?_,?_⟩⟩
  · have pos := mul_nonneg (div_pos hk (by norm_num : (0:ℝ) < 2)).le
      (sq_nonneg (x-trial k A t))
    linarith only [(abs_le.mp low).1,fee x dx,complete_square hk A B t x,pos]
  · linarith only [(abs_le.mp high).2,fee _ dy,test,e]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.complete_square
#print axioms MHDFourCusp.MHD.General.OnePeak.shift_bound
#print axioms MHDFourCusp.MHD.General.OnePeak.compare_min
