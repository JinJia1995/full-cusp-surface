import MHDFourCusp.HighAffineConvert

/-!
# Undoing all mixed derivatives up to a fixed order

The common error is ε¹¹³ rⁿ. For a state derivative of order at most n
the factors r cancel. The extra derivative allowed for the position is
paid for by the factor r in undoing the normalized height. The reference
spacing appears in the numerator once for each label derivative.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp
open MHD MHD.PressureWord
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ε r j a b C : ℝ} {n : ℕ} {α : Word} {p q : Point}
  {F G : Point → Q} {Φ Ψ : Point → ℝ}

theorem undo_word (hr : 0 < r) (hu : r ≤ 1) (hj : 0 < j)
    (hb : 1 ≤ b) (hjb : j ≤ b) (hC : 0 ≤ C) (hα : α.length ≤ n)
    {v : E} (h : ‖wordFactor r j α • v‖ ≤ C * r^n) :
    ‖v‖ ≤ C * b^n := by
  have hc := List.count_le_length (a := normalIndex) (l := α)
  have hjb' : j^(α.count normalIndex) ≤ b^n :=
    (pow_le_pow_left₀ hj.le hjb _).trans (pow_le_pow_right₀ hb (hc.trans hα))
  have hr' := pow_le_pow_of_le_one hr.le hu hα
  rw [norm_smul,Real.norm_eq_abs,wordFactor,
    abs_of_pos (div_pos (pow_pos hr _) (pow_pos hj _)),div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos hj _)] at h
  apply le_of_mul_le_mul_left _ (pow_pos hr α.length)
  exact h.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hr' hC) hjb'
    (pow_pos hj _).le (mul_nonneg hC (pow_pos hr _).le)).trans_eq (by ring))

theorem error_eq (he : 0 < ε) (n : ℕ) :
    |error n ε| = ε^113 * (radius ε)^n := by
  rw [error,abs_of_pos (pow_pos he _),pow_add,pow_mul]
  rfl

theorem undo_jet_weighted (hF : ContDiffAt ℝ ∞ F p) (hG : ContDiffAt ℝ ∞ G q)
    (he : 0 < ε) (hu : ε ≤ 1) (hj' : 0 < j) (hb : 1 ≤ b) (hj : j ≤ b) (hC : 0 ≤ C) (hα : α.length ≤ n)
    (h : ‖jet α (convert ε j ∘ F ∘ rescale p (radius ε) j) 0 -
      jet α (convert ε j ∘ G ∘ rescale q (radius ε) j) 0‖ ≤ C * |error n ε|) :
    ‖convert ε j (jet α F p - jet α G q)‖ ≤ C * b^n * ε^113 := by
  have hr : 0 < radius ε := pow_pos he _
  have h₁ : radius ε ≤ 1 := pow_le_one₀ he.le hu
  rw [jet_rescaled_state hF,jet_rescaled_state hG,← smul_sub,error_eq he,← mul_assoc] at h
  have ht := undo_word hr h₁ hj' hb hj (mul_nonneg hC (pow_pos he _).le) hα h
  change ‖convertL ε j (jet α F p - jet α G q)‖ ≤ _
  rw [map_sub,mul_right_comm C]
  exact ht

theorem undo_jet_state (hF : ContDiffAt ℝ ∞ F p) (hG : ContDiffAt ℝ ∞ G q)
    (he : 0 < ε) (hu : ε ≤ 1) (ha : 0 < a) (hb : 1 ≤ b)
    (hl : a * ε^51 ≤ j) (hj : j ≤ b) (hC : 0 ≤ C) (hα : α.length ≤ n)
    (h : ‖jet α (convert ε j ∘ F ∘ rescale p (radius ε) j) 0 -
      jet α (convert ε j ∘ G ∘ rescale q (radius ε) j) 0‖ ≤ C * |error n ε|) :
    ‖jet α F p - jet α G q‖ ≤ C * b^n * max b a⁻¹ * ε^63 := by
  have hj' := lt_of_lt_of_le (mul_pos ha (pow_pos he _)) hl
  have hc : 0 ≤ C * b^n := mul_nonneg hC (pow_nonneg (zero_le_one.trans hb) _)
  exact undo_convert he hu ha hb hl hj hc (undo_jet_weighted hF hG he hu hj' hb hj hC hα h)

theorem undo_jet_position (hΦ : ContDiffAt ℝ ∞ Φ p) (hΨ : ContDiffAt ℝ ∞ Ψ q)
    (he : 0 < ε) (hu : ε ≤ 1) (hj : 0 < j) (hb : 1 ≤ b) (hjb : j ≤ b)
    (hC : 0 ≤ C) (hα : α.length ≤ n+1) (hp : 0 < α.length)
    (h : ‖jet α (height p (radius ε) j Φ) 0 - jet α (height q (radius ε) j Ψ) 0‖ ≤
      C * |error n ε|) :
    ‖jet α Φ p - jet α Ψ q‖ ≤ C * b^(n+1) * ε^113 := by
  have hr : 0 < radius ε := pow_pos he _
  have h₁ : radius ε ≤ 1 := pow_le_one₀ he.le hu
  rw [jet_height hΦ _ _ hp,jet_height hΨ _ _ hp,← mul_sub,mul_assoc,
    norm_mul (radius ε)⁻¹,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
    inv_mul_le_iff₀ hr,error_eq he] at h
  rw [mul_right_comm C]
  apply undo_word hr h₁ hj hb hjb (mul_nonneg hC (pow_pos he _).le) hα
  rw [smul_eq_mul]
  exact h.trans_eq (by ring)

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
