import Cusp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Right-derivative comparison and monotonicity of the minimum clock.
These facts do not require any spatial or chart hypotheses. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set

namespace Top
theorem integrate_right {E f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (he : ContinuousOn E (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ v, HasDerivWithinAt E v (Ici t) t ∧ v ≤ f t) :
    E b ≤ E a + ∫ t in a..b, f t := by
  let V := fun t : ℝ => f (max a (min t b))
  have cv : Continuous V := hf.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun t => ⟨le_max_left _ _,max_le hab (min_le_right _ _)⟩)
  have eq (t : ℝ) (ht : t ∈ Icc a b) : V t = f t := by
    simp only [V,min_eq_left ht.2,max_eq_right ht.1]
  let I := fun t => ∫ s in a..t, V s
  have dI (t : ℝ) : HasDerivAt I (V t) t :=
    intervalIntegral.integral_hasDerivAt_right (cv.intervalIntegrable a t)
      (cv.stronglyMeasurableAtFilter _ _) cv.continuousAt
  have hI : Continuous I := continuous_iff_continuousAt.mpr fun t => (dI t).continuousAt
  have hs : E b - I b ≤ E a - I a := by
    refine Time.nonincrease hab (he.sub hI.continuousOn) ?_
    intro t ht
    obtain ⟨v,hv,hle⟩ := hd t ht
    exact ⟨_,hv.sub (dI t).hasDerivWithinAt,
      sub_nonpos.mpr (hle.trans_eq (eq t (Ico_subset_Icc_self ht)).symm)⟩
  have hb : I b = ∫ t in a..b, f t := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    exact eq
  rw [hb,show I a = 0 by simp [I]] at hs
  linarith only [hs]

end Top

namespace Closing
variable {a b₁ c₀ t : ℝ} {m : ℝ → ℝ}

theorem fall (h : Time.Clock m a b₁ c₀) (ht : t ∈ Icc a b₁) : m t ≤ m a := by
  have hh : m t ≤ m a + ∫ _ in a..t, (0:ℝ) := by
    apply Top.integrate_right ht.1 (h.cont.mono (Icc_subset_Icc_right ht.2)) continuousOn_const
    intro s hs
    obtain ⟨v,hv,hv'⟩ := h.falls s ⟨hs.1,hs.2.trans_le ht.2⟩
    exact ⟨v,hv,hv'.trans (neg_nonpos.mpr h.rate.le)⟩
  simpa using hh

end Closing
end MHDFourCusp.MHD.PressureWord
end
