import MHDFourCusp.PeakModel

/-!
# Inverting a perturbed compression rate with a uniform cubic error
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {t C D r τ : ℝ}

theorem invert (hc : 0 ≤ C) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : τ ≤ τ₀+1) (hr : 0 < r) (e : τ = 1/r)
    (g : |r - peak + D*t^2| ≤ C*t^3) :
    |τ-τ₀-D/peak^2*t^2| ≤
      ((τ₀+1)*(C/peak + (C+|D|) * |D|/peak^2))*t^3 := by
  have hp := peak_pos
  have he : τ*r = 1 := by rw [e,one_div,inv_mul_cancel₀ hr.ne']
  have pos : 0 < τ := e.symm ▸ one_div_pos.mpr hr
  have t₀ := ht.1
  have h₁ : t^3 ≤ t^2 := by
    rw [pow_succ t 2]
    exact mul_le_of_le_one_right (sq_nonneg t) ht.2
  have h₂ : |peak-r| ≤ (C+|D|)*t^2 := by
    rw [abs_sub_comm,show r-peak = r-peak+D*t^2-D*t^2 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg t),add_mul]
    exact add_le_add_right (g.trans (mul_le_mul_of_nonneg_left h₁ hc)) _
  have eq : τ-τ₀-D/peak^2*t^2 =
      τ * (-(r-peak+D*t^2)/peak + (peak-r)*D*t^2/peak^2) := by
    change τ-1/peak-D/peak^2*t^2 = _
    field_simp
    linear_combination peak * (peak+D*t^2) * he
  rw [eq,abs_mul,abs_of_pos pos,mul_assoc (τ₀+1)]
  refine mul_le_mul hs ?_ (abs_nonneg _) (by linarith only [τ₀_pos])
  refine (abs_add_le _ _).trans ?_
  rw [abs_div,abs_neg,abs_of_pos hp,abs_div,abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg t),abs_of_nonneg (sq_nonneg peak),add_mul]
  apply add_le_add
  · rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right g hp.le
  · rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have a := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ |D| * t^2)
    have b := mul_le_of_le_one_right (by positivity : 0 ≤ (C+|D|) * |D| * t^3) ht.2
    linarith only [a,b]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.invert
