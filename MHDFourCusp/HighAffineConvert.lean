import MHDFourCusp.HighAffineGraph

/-!
# Undoing the change of pressure units at the center

The spacing j in the dilation is frozen at the center of the reference
chart. Thus the change of units on the packed state is a fixed linear
map. Its inverse multiplies the residual by ε/j. The bound
j ≥ a ε⁵¹ costs at most fifty powers of ε in this step.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp
open MHD MHD.PressureWord
open scoped ContDiff

variable {p : Point} {F : Point → Q} {ε j a b C : ℝ}

/-- The same linear map acts on all the derivative words. -/
def convertL (ε j : ℝ) : Q →L[ℝ] Q where
  toFun := convert ε j
  map_add' x y := by simp [convert,mul_add,smul_add]
  map_smul' s x := by simp [convert,smul_comm (j/ε) s,mul_left_comm j⁻¹ s]
  cont := continuous_fst.prodMk
    (((continuous_const.mul continuous_snd.fst.fst).prodMk continuous_snd.fst.snd).prodMk
      (continuous_const.smul continuous_snd.snd))

theorem jet_convert (hF : ContDiffAt ℝ ∞ F p) (ε j : ℝ) (α : Word) :
    jet α (convert ε j ∘ F) p = convert ε j (jet α F p) :=
  jet_linear hF (convertL ε j) α

theorem jet_rescaled_state (hF : ContDiffAt ℝ ∞ F p) (r j ε : ℝ) (α : Word) :
    jet α (convert ε j ∘ F ∘ rescale p r j) 0 =
      wordFactor r j α • convert ε j (jet α F p) := by
  have hd : ContDiffAt ℝ ∞ F (rescale p r j 0) := by simpa
  rw [jet_convert (hd.comp 0 (rescale_smooth p r j).contDiffAt),jet_rescale hF]
  exact (convertL ε j).map_smul _ _

theorem undo_convert_norm (he : 0 < ε) (hj : 0 < j) (v : Q) :
    ‖v‖ ≤ max (max 1 j) (ε/j) * ‖convert ε j v‖ := by
  let A := ‖convert ε j v‖
  let T := max (max 1 j) (ε/j)
  have ha : 0 ≤ A := norm_nonneg _
  have h₁ : A ≤ T * A := le_mul_of_one_le_left ha
    ((le_max_left _ _).trans (le_max_left _ _))
  have h₂ : j * A ≤ T * A := mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_left _ _)) ha
  have h₃ : ε/j * A ≤ T * A := mul_le_mul_of_nonneg_right (le_max_right _ _) ha
  have hs := norm_snd_le (convert ε j v)
  have hg := (norm_fst_le _).trans hs
  have hJ : ‖j⁻¹ * v.2.1.1‖ ≤ A := (norm_fst_le _).trans hg
  have hw : ‖(j/ε) • v.2.2‖ ≤ A := (norm_snd_le _).trans hs
  rw [Prod.norm_def,Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,max_le_iff]
  refine ⟨(norm_fst_le (convert ε j v)).trans h₁,⟨?_,((norm_snd_le _).trans hg).trans h₁⟩,?_⟩
  · rw [norm_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hj),
      inv_mul_le_iff₀ hj] at hJ
    exact hJ.trans h₂
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hj he),
      ← inv_div,inv_mul_le_iff₀ (div_pos he hj)] at hw
    exact hw.trans h₃

theorem undo_unit_price (he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < a) (hb : 1 ≤ b)
    (hl : a * ε^51 ≤ j) (hj : j ≤ b) :
    max (max 1 j) (ε/j) * ε^113 ≤ max b a⁻¹ * ε^63 := by
  have hj' := lt_of_lt_of_le (mul_pos ha (pow_pos he _)) hl
  rw [max_mul_of_nonneg _ _ (pow_pos he _).le,max_le_iff]
  constructor
  · exact mul_le_mul ((max_le hb hj).trans (le_max_left _ _))
      (pow_le_pow_of_le_one he.le hu (by decide)) (pow_pos he _).le
      ((zero_le_one.trans hb).trans (le_max_left _ _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos he _).le)
  rw [div_mul_eq_mul_div,div_le_iff₀ hj']
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl
    (mul_nonneg (inv_nonneg.mpr ha.le) (pow_pos he _).le))
  apply le_of_eq
  rw [mul_mul_mul_comm,inv_mul_cancel₀ ha.ne',one_mul,← pow_add,← pow_succ']

theorem undo_convert (he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < a) (hb : 1 ≤ b)
    (hl : a * ε^51 ≤ j) (hj : j ≤ b) (hC : 0 ≤ C)
    {v : Q} (hv : ‖convert ε j v‖ ≤ C * ε^113) :
    ‖v‖ ≤ C * max b a⁻¹ * ε^63 := by
  have hj' := lt_of_lt_of_le (mul_pos ha (pow_pos he _)) hl
  refine (undo_convert_norm he hj' v).trans
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_)
  rw [mul_left_comm, mul_assoc C]
  exact mul_le_mul_of_nonneg_left (undo_unit_price he hu ha hb hl hj) hC

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
