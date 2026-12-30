import MHDFourCusp.PeakRate
import MHDFourCusp.PeakShift

/-!
# Uniform first variation of the reciprocal compression
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {U : ℝ → ℝ} {r x τ : ℝ} {i : Family}

def first (U : ℝ → ℝ) (i : Family) :=
  response i * deriv U (a₀ i)/peak^2

def cost (i : Family) :=
  (τ₀+1)*(response i^2/curvature/peak + response i^2/peak^2)

theorem variation_time (hu : ContDiff ℝ ∞ U) (h : Small 2 r U)
    (m : Localization.Minimum (P U i) x τ) (g : Confined i x τ) :
    |τ-τ₀-first U i| ≤ cost i*r^2 := by
  let R := -P U i x
  let D := response i * deriv U (a₀ i)
  have hr : 0 < R := neg_pos.mpr m.negative
  have pos : 0 < τ := m.time.symm ▸ one_div_pos.mpr hr
  have hp := peak_pos
  have he : τ*R = 1 := by rw [m.time,one_div,inv_mul_cancel₀ hr.ne']
  have eq : τ-τ₀-first U i = τ * (-(R-peak+D)/peak + (peak-R)*D/peak^2) := by
    change τ-1/peak-D/peak^2 = _
    field_simp
    linear_combination peak * (peak+D) * he
  rw [eq,abs_mul,abs_of_pos pos,cost,mul_assoc (τ₀+1)]
  refine mul_le_mul g.2 ?_ (abs_nonneg _) (by linarith only [τ₀_pos])
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_neg,abs_of_pos hp,abs_div,abs_mul,abs_of_nonneg (sq_nonneg peak),add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (variation_rate hu h m g) hp.le
  rw [div_mul_eq_mul_div,← mul_pow]
  have a := (rate_range hu h m).1
  exact div_le_div_of_nonneg_right
    (by rw [sq]; exact mul_le_mul a (h.weighted _ _) (abs_nonneg _) ((abs_nonneg _).trans a))
    (sq_nonneg _)

theorem first_bound (h : Small 2 r U) (i : Family) :
    |first U i| ≤ response i/peak^2*r := by
  rw [first,abs_div,abs_of_nonneg (sq_nonneg peak),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (h.weighted _ _) (sq_nonneg _)

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.variation_time
#print axioms MHDFourCusp.MHD.General.OnePeak.first_bound
