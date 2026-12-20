import PlaneCell

/-!
# Smooth representatives of a physical solution on closed time intervals

The time change is the identity on a neighborhood of the closed
interval from the entrance to the chosen endpoint. Outside the open
time interval of regularity it returns to the entrance time. Interpolating
between these two maps keeps every evaluation strictly inside the open
interval. The change in the physical point is entirely in the time
direction, so transverse periods are preserved.
-/
namespace Cusp.StripNorm
open Set Filter Reg
open scoped Topology ContDiff
noncomputable section

variable {t₀ endTime : ℝ}

def prefixWeight (v : Ico t₀ endTime) (s : ℝ) : ℝ :=
  coneStep (s/(t₀/2)) * coneStep ((endTime-s)/((endTime-(v : ℝ))/2))

def prefixTime (v : Ico t₀ endTime) (s : ℝ) : ℝ :=
  (1-prefixWeight v s)*t₀ + prefixWeight v s*s

theorem prefixTime_smooth (v : Ico t₀ endTime) : ContDiff ℝ ∞ (prefixTime v) := by
  have h : ContDiff ℝ ∞ (prefixWeight v) :=
    (coneStep_smooth.comp (contDiff_id.div_const _)).mul
      (coneStep_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))
  exact ((contDiff_const.sub h).mul contDiff_const).add (h.mul contDiff_id)

theorem prefixTime_range (ht : 0 < t₀) (v : Ico t₀ endTime) (s : ℝ) :
    prefixTime v s ∈ Ioo 0 endTime := by
  have start : t₀ ∈ Ioo 0 endTime := ⟨ht,v.property.1.trans_lt v.property.2⟩
  have hd : 0 < (endTime-(v : ℝ))/2 := half_pos (sub_pos.mpr v.property.2)
  by_cases hs : s ∈ Ioo 0 endTime
  · have low : 0 ≤ prefixWeight v s := mul_nonneg (coneStep_nonneg _) (coneStep_nonneg _)
    have high : prefixWeight v s ≤ 1 :=
      (mul_le_of_le_one_right (coneStep_nonneg _) (coneStep_le_one _)).trans (coneStep_le_one _)
    exact (convex_Ioo (𝕜 := ℝ) 0 endTime) start hs (sub_nonneg.mpr high) low
      (sub_add_cancel _ _)
  · have zero : prefixWeight v s = 0 := by
      rcases le_or_gt s 0 with h | h
      · have h' : s/(t₀/2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (half_pos ht).le
        rw [prefixWeight,coneStep_zero h',zero_mul]
      · have he : endTime ≤ s := le_of_not_gt fun he => hs ⟨h,he⟩
        rw [prefixWeight,coneStep_zero (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr he) hd.le),mul_zero]
    simpa only [prefixTime,zero,sub_zero,one_mul,zero_mul,add_zero] using start

theorem prefixTime_germ (ht : 0 < t₀) (v : Ico t₀ endTime) {s : ℝ} (hs : s ∈ Icc t₀ (v : ℝ)) :
    prefixTime v =ᶠ[𝓝 s] id := by
  have left : t₀/2 < s := (half_lt_self ht).trans_le hs.1
  have right : s < endTime-(endTime-(v : ℝ))/2 := by linarith only [hs.2,v.property.2]
  filter_upwards [Ioo_mem_nhds left right] with u hu
  have hl : 1 ≤ u/(t₀/2) := (one_le_div (half_pos ht)).mpr hu.1.le
  have hr : 1 ≤ (endTime-u)/((endTime-(v : ℝ))/2) := by
    apply (one_le_div (half_pos (sub_pos.mpr v.property.2))).mpr
    linarith only [hu.2]
  simp only [prefixTime,prefixWeight,coneStep_one hl,coneStep_one hr,one_mul,sub_self,
    zero_mul,zero_add,id_eq]

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def prefixField (θ : D →L[ℝ] ℝ) (e₀ : D) (t₀ endTime : ℝ) (U : D → E)
    (v : Ico t₀ endTime) (x : D) : E :=
  U (x + (prefixTime v (θ x)-θ x) • e₀)

theorem prefixField_germ (θ : D →L[ℝ] ℝ) (e₀ : D) (t₀ endTime : ℝ) (U : D → E)
    (v : Ico t₀ endTime) {x : D} (ht : 0 < t₀) (hx : θ x ∈ Icc t₀ (v : ℝ)) :
    prefixField θ e₀ t₀ endTime U v =ᶠ[𝓝 x] U := by
  filter_upwards [(θ.continuous.tendsto x).eventually (prefixTime_germ ht v hx)] with y hy
  simp only [prefixField,hy,id_eq,sub_self,zero_smul,add_zero]

variable {θ : D →L[ℝ] ℝ} {e₀ Δ : D} {U : D → E}

theorem prefixField_periodic (hΔ : θ Δ = 0) (hU : Function.Periodic U Δ)
    (v : Ico t₀ endTime) : Function.Periodic (prefixField θ e₀ t₀ endTime U v) Δ := by
  intro x
  rw [prefixField,prefixField,map_add,hΔ,add_zero,add_right_comm x Δ]
  exact hU _

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem prefixField_smooth (hθ : θ e₀ = 1) (ht : 0 < t₀)
    (hU : ∀ x, θ x ∈ Ioo 0 endTime → ContDiffAt ℝ ∞ U x)
    (v : Ico t₀ endTime) : ContDiff ℝ ∞ (prefixField θ e₀ t₀ endTime U v) := by
  let P := fun x => x + (prefixTime v (θ x)-θ x) • e₀
  have smooth : ContDiff ℝ ∞ P :=
    contDiff_id.add ((((prefixTime_smooth v).comp θ.contDiff).sub θ.contDiff).smul contDiff_const)
  have range (x : D) : θ (P x) ∈ Ioo 0 endTime := by
    have read : θ (P x) = prefixTime v (θ x) := by
      rw [show P x = x + (prefixTime v (θ x)-θ x) • e₀ from rfl,map_add,map_smul,hθ,
        smul_eq_mul,mul_one]
      ring
    rw [read]
    exact prefixTime_range ht v _
  exact contDiff_iff_contDiffAt.mpr fun x => (hU (P x) (range x)).comp x smooth.contDiffAt

end
end Cusp.StripNorm
