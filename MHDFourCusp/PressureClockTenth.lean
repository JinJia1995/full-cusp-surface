import Cusp

/-! The actual spacing clock supplies the additional tenth in the upper
supremum weight, without a new pointwise assumption. -/
set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.ShortStrip
open Cusp Set

theorem clock_tenth_gain {m : ℝ → ℝ} {a b c₀ A ε t : ℝ}
    (w : Time.Clock m a b c₀) (he : 0 < ε) (hA : 0 ≤ A)
    (hentrance : m a ≤ A * ε^51) (hε : ε ≤ 1) (ht : t ∈ Icc a b) :
    m t ^ (1/10 : ℝ) ≤ A ^ (1/10 : ℝ) * ε := by
  have hm : m t ≤ m a :=
    Time.nonincrease ht.1 (w.cont.mono (Icc_subset_Icc_right ht.2)) fun z hz => by
      obtain ⟨v, hv, hl⟩ := w.falls z ⟨hz.1, hz.2.trans_le ht.2⟩
      exact ⟨v, hv, hl.trans (neg_nonpos.mpr w.rate.le)⟩
  have hp : ε^51 ≤ ε^10 := pow_le_pow_of_le_one he.le hε (by decide)
  refine (Real.rpow_le_rpow (w.pos t ht).le
    ((hm.trans hentrance).trans (mul_le_mul_of_nonneg_left hp hA))
    (by norm_num : (0:ℝ) ≤ 1/10)).trans_eq ?_
  rw [Real.mul_rpow hA (pow_nonneg he.le _),
    ← Real.rpow_natCast_mul he.le]
  norm_num [Real.rpow_one]

end MHDFourCusp.ShortStrip

#print axioms MHDFourCusp.ShortStrip.clock_tenth_gain
