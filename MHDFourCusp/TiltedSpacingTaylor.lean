import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product

/-- Both Taylor upper bounds are at the same fixed tilted time. -/
theorem sqrt_spacing_of_two_sided_taylor (J d r M : ℝ) (hJ : 0 < J) (hJ1 : J ≤ 1)
    (hr : 0 < r) (hM : 0 ≤ M)
    (hp : ∀ h, 0 < h → h ≤ r → 0 ≤ J + d*h + (M/2)*h^2)
    (hm : ∀ h, 0 < h → h ≤ r → 0 ≤ J - d*h + (M/2)*h^2) :
    |d| ≤ (max 1 r⁻¹ + M/2) * Real.sqrt J := by
  let y := Real.sqrt J
  let h := min r y
  have hy : 0 < y := Real.sqrt_pos.2 hJ
  have hy2 : y^2 = J := Real.sq_sqrt hJ.le
  have hy1 : y ≤ 1 := by nlinarith [sq_nonneg (y-1)]
  have hh : 0 < h := lt_min hr hy
  have hhr : h ≤ r := min_le_left _ _
  have hhy : h ≤ y := min_le_right _ _
  have hd : |d| ≤ J/h + (M/2)*h := by
    have hb : |d| * h ≤ J + (M/2)*h^2 := by
      rcases le_total 0 d with hd0 | hd0
      · rw [abs_of_nonneg hd0]
        linarith [hm h hh hhr]
      · rw [abs_of_nonpos hd0]
        linarith [hp h hh hhr]
    have hb' := (le_div_iff₀ hh).2 hb
    convert hb' using 1
    field_simp [ne_of_gt hh]
    ring
  have hjh : J/h ≤ max 1 r⁻¹ * y := by
    rcases le_total y r with hcase | hcase
    · have he : h = y := min_eq_right hcase
      rw [he]
      calc
        J/y = y := by apply (div_eq_iff (ne_of_gt hy)).2; nlinarith
        _ ≤ max 1 r⁻¹ * y := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) r⁻¹) hy.le)
    · have he : h = r := min_eq_left hcase
      rw [he, div_eq_mul_inv, mul_comm J]
      have hjy : J ≤ y := by nlinarith [mul_nonneg hy.le (sub_nonneg.2 hy1)]
      exact (mul_le_mul_of_nonneg_left hjy (inv_nonneg.2 hr.le)).trans
        (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) r⁻¹) hy.le)
  calc
    |d| ≤ J/h + (M/2)*h := hd
    _ ≤ max 1 r⁻¹ * y + (M/2)*y :=
      add_le_add hjh (mul_le_mul_of_nonneg_left hhy (by positivity))
    _ = (max 1 r⁻¹ + M/2) * Real.sqrt J := by rw [add_mul]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
