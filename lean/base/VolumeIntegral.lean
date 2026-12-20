import VolumePoint

/-!
# Integration of a geometric source pairing

The direct source estimate loses eight fifths after squaring.
The factor from Young's inequality restores four fifths.
-/
namespace Cusp.StripNorm
open MeasureTheory
noncomputable section

def volumeFactor (K R G Lv Ce : ℝ) := 1 + K + R + 2*Lv^2 + G*Ce

theorem volumeFactor_nonneg {K R G Ce : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (Lv : ℝ) (he : 0 ≤ Ce) : 0 ≤ volumeFactor K R G Lv Ce := by
  unfold volumeFactor
  positivity

variable {μ K R G w F Lv Ce : ℝ}

theorem volume_factor {d v r : ℝ} (hm : 0 < μ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hG : 0 ≤ G)
    (hd : w*d ≤ F^2) (hv : w*v ≤ Lv^2 * F^2)
    (hr : w*r ≤ Ce * μ^(-(8:ℝ)/5) * F^2) :
    w * volumeMajor μ K R G d v r ≤ volumeFactor K R G Lv Ce * μ^(-(4:ℝ)/5) * F^2 := by
  have hu := TopTest.scaled_pair (a := (4:ℝ)/5) hm hr
  rw [show (4:ℝ)/5 + -(8:ℝ)/5 = -4/5 by norm_num] at hu
  have ha := add_le_add (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 1+K+R by positivity)) (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2))
  have hb := add_le_add (mul_le_mul_of_nonneg_left ha
    (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le) (mul_le_mul_of_nonneg_left hu hG)
  unfold volumeMajor volumeFactor
  convert hb using 1 <;> ring

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}

theorem volume_integral {d v r f : Ω → ℝ}
    (hm : 0 < μ) (hK : 0 ≤ K) (hR : 0 ≤ R) (hG : 0 ≤ G) (hw : 0 ≤ w)
    (id₁ : Integrable d m) (iv : Integrable v m) (ir : Integrable r m)
    (hf : Integrable f m)
    (hd : w * (∫ z, d z ∂m) ≤ F^2)
    (hv : w * (∫ z, v z ∂m) ≤ Lv^2 * F^2)
    (hr : w * (∫ z, r z ∂m) ≤ Ce * μ^(-(8:ℝ)/5) * F^2)
    (hp : ∀ z, |f z| ≤ volumeMajor μ K R G (d z) (v z) (r z)) :
    w * (∫ z, |f z| ∂m) ≤ volumeFactor K R G Lv Ce * μ^(-(4:ℝ)/5) * F^2 := by
  have h₁ := id₁.const_mul (1+K+R)
  have h₂ := iv.const_mul 2
  have h₃ := (h₁.add h₂).const_mul (μ^(-(4:ℝ)/5))
  have h₄ := ir.const_mul (μ^((4:ℝ)/5)*G)
  have hi := integral_mono hf.abs (h₃.add h₄) hp
  rw [integral_add' h₃ h₄, integral_const_mul (μ^(-(4:ℝ)/5)), integral_add' h₁ h₂] at hi
  simp only [integral_const_mul] at hi
  exact (mul_le_mul_of_nonneg_left hi hw).trans (volume_factor hm hK hR hG hd hv hr)

end
end Cusp.StripNorm
