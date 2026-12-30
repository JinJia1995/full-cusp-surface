import MHDFourCusp.PressureGain

/-! The actual spacing clock supplies the additional tenth in the upper
supremum weight, without a new pointwise assumption. -/
set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.ShortStrip
open Cusp Set

theorem tenth_gain {m : ℝ → ℝ} {a b c₀ A c ε t : ℝ}
    (w : Time.Clock m a b c₀) (s : Scale m a c₀ A c ε)
    (hε : ε ≤ 1) (ht : t ∈ Icc a b) :
    m t ^ (1/10 : ℝ) ≤ A ^ (1/10 : ℝ) * ε := by
  let w' := restrict w ht
  have hm : m t ≤ m a :=
    Time.nonincrease w'.ordered w'.cont fun z hz => by
      obtain ⟨v, hv, hl⟩ := w'.falls z hz
      exact ⟨v, hv, hl.trans (neg_nonpos.mpr w'.rate.le)⟩
  have hp : ε^51 ≤ ε^10 := pow_le_pow_of_le_one s.pos.le hε (by decide)
  refine (Real.rpow_le_rpow (w.pos t ht).le
    ((hm.trans s.entrance).trans (mul_le_mul_of_nonneg_left hp s.upper))
    (by norm_num : (0:ℝ) ≤ 1/10)).trans_eq ?_
  rw [Real.mul_rpow s.upper (pow_nonneg s.pos.le _),
    ← Real.rpow_natCast_mul s.pos.le]
  norm_num [Real.rpow_one]

end MHDFourCusp.ShortStrip

#print axioms MHDFourCusp.ShortStrip.tenth_gain
