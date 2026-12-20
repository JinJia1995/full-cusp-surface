import TimePrefix

/-!
# A time change up to the restart

The reference solution is regular on the open interval from −b to T.
We keep the time unchanged near the closed interval from 0 to h and
return to time zero outside the interval of regularity. The two factors
leave a margin at each endpoint, including at the initial time.
-/
namespace Cusp.SimpleWave
open Set Filter Reg
open scoped ContDiff Topology
noncomputable section

def preTime (b T h : ℝ) (s : ℝ) : ℝ :=
  coneStep ((s+b)/(b/2)) * coneStep ((T-s)/((T-h)/2)) * s

theorem preTime_smooth (b T h : ℝ) : ContDiff ℝ ∞ (preTime b T h) :=
  ((coneStep_smooth.comp ((contDiff_id.add contDiff_const).div_const _)).mul
    (coneStep_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))).mul contDiff_id

theorem preTime_range {b T h : ℝ} (hb : 0 < b) (hh : h ∈ Ico 0 T) (s : ℝ) :
    preTime b T h s ∈ Ioo (-b) T := by
  have zero : (0 : ℝ) ∈ Ioo (-b) T := ⟨neg_neg_of_pos hb,hh.1.trans_lt hh.2⟩
  by_cases hs : s ∈ Ioo (-b) T
  · let w := coneStep ((s+b)/(b/2)) * coneStep ((T-s)/((T-h)/2))
    have low : 0 ≤ w := mul_nonneg (coneStep_nonneg _) (coneStep_nonneg _)
    have high : w ≤ 1 :=
      (mul_le_of_le_one_right (coneStep_nonneg _) (coneStep_le_one _)).trans (coneStep_le_one _)
    have mem := (convex_Ioo (𝕜 := ℝ) (-b) T) zero hs (sub_nonneg.mpr high) low
      (sub_add_cancel _ _)
    simpa only [smul_eq_mul,mul_zero,zero_add] using mem
  · have outside : preTime b T h s = 0 := by
      rcases le_or_gt s (-b) with left | left
      · have h₀ : (s+b)/(b/2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith only [left]) (half_pos hb).le
        rw [preTime,coneStep_zero h₀,zero_mul,zero_mul]
      · have right : T ≤ s := le_of_not_gt fun lt => hs ⟨left,lt⟩
        have h₀ : (T-s)/((T-h)/2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr right) (half_pos (sub_pos.mpr hh.2)).le
        rw [preTime,coneStep_zero h₀,mul_zero,zero_mul]
    rw [outside]
    exact zero

theorem preTime_germ {b T h s : ℝ} (hb : 0 < b) (hh : h ∈ Ico 0 T) (hs : s ∈ Icc 0 h) :
    preTime b T h =ᶠ[𝓝 s] id := by
  have left : -(b/2) < s := (neg_neg_of_pos (half_pos hb)).trans_le hs.1
  have right : s < T-(T-h)/2 := by linarith only [hs.2,hh.2]
  filter_upwards [Ioo_mem_nhds left right] with u hu
  have hl : 1 ≤ (u+b)/(b/2) := (one_le_div (half_pos hb)).mpr (by linarith only [hu.1])
  have hr : 1 ≤ (T-u)/((T-h)/2) :=
    (one_le_div (half_pos (sub_pos.mpr hh.2))).mpr (by linarith only [hu.2])
  rw [preTime,coneStep_one hl,coneStep_one hr,one_mul,one_mul,id_eq]

end
end Cusp.SimpleWave
