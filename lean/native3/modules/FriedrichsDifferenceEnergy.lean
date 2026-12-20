import FriedrichsEnergyTime
import FriedrichsSquaredComparison
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Cusp.LocalConstruction
open scoped InnerProductSpace
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype I]

/-- Squared energy estimate for a Lipschitz mismatch plus a small
additive consistency defect; valid in both time directions. -/
theorem weighted_difference_energy_slope
    {S : ℝ → H →L[ℝ] H} {S' : H →L[ℝ] H} {w : ℝ → H} {t : ℝ}
    (P : I → H) (R : H) (ρ : I → ℝ)
    (hS : HasDerivAt S S' t) (hw : HasDerivAt w (-(∑ j, P j)+R) t)
    (hSym : ∀ v z, ⟪S t v,z⟫_ℝ = ⟪v,S t z⟫_ℝ)
    {c K D L ε : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hD : 0 ≤ D) (hL : 0 ≤ L)
    (hρ : ∀ j, 0 ≤ ρ j)
    (hCo : c * ‖w t‖^2 ≤ ⟪S t (w t),w t⟫_ℝ)
    (hOp : ‖S t‖ ≤ K) (hDT : ‖S'‖ ≤ D)
    (hR : ‖R‖ ≤ L * ‖w t‖ + ε)
    (hP : ∀ j, |⟪S t (w t),P j⟫_ℝ| ≤ ρ j * ‖w t‖^2) :
    |deriv (fun s => ⟪S s (w s),w s⟫_ℝ) t| ≤
      ((D+2*(∑ j, ρ j)+2*K*L+K)/c) * ⟪S t (w t),w t⟫_ℝ + K * ε^2 := by
  let v := w t
  have h₁ : |⟪S' v,v⟫_ℝ| ≤ D*‖v‖^2 := calc
    _ ≤ ‖S' v‖*‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (D*‖v‖)*‖v‖ := mul_le_mul_of_nonneg_right
      (((S').le_opNorm _).trans (mul_le_mul_of_nonneg_right hDT (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring
  have h₂ : |⟪S t v,∑ j, P j⟫_ℝ| ≤ (∑ j, ρ j)*‖v‖^2 := by
    rw [inner_sum, Finset.sum_mul]
    refine ((by simpa only [Real.norm_eq_abs] using
      norm_sum_le Finset.univ (fun j => ⟪S t v,P j⟫_ℝ)) :
      |∑ j, ⟪S t v,P j⟫_ℝ| ≤ ∑ j, |⟪S t v,P j⟫_ℝ|).trans
      (Finset.sum_le_sum fun j _ => hP j)
  have h₃ : |⟪S t v,R⟫_ℝ| ≤ K*‖v‖*(L*‖v‖+ε) := calc
    _ ≤ ‖S t v‖*‖R‖ := abs_real_inner_le_norm _ _
    _ ≤ _ := mul_le_mul (((S t).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right hOp (norm_nonneg _))) hR (norm_nonneg _) (by positivity)
  have hY : 2*K*‖v‖*ε ≤ K*‖v‖^2+K*ε^2 := by
    have h := mul_nonneg hK (sq_nonneg (‖v‖-ε))
    nlinarith only [h]
  rw [(weighted_energy_hasDerivAt hS hw hSym).deriv]
  rw [inner_add_right,inner_neg_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h₂₃ := (abs_add_le (-⟪S t v, ∑ j, P j⟫_ℝ) ⟪S t v,R⟫_ℝ).trans
    (add_le_add (by simpa only [abs_neg] using h₂) h₃)
  have hh := add_le_add h₁ (mul_le_mul_of_nonneg_left h₂₃ (by norm_num : (0 : ℝ) ≤ 2))
  refine hh.trans ?_
  let a := D+2*(∑ j, ρ j)+2*K*L+K
  have ha : 0 ≤ a := by
    have hh : 0 ≤ ∑ j, ρ j := Finset.sum_nonneg fun j _ => hρ j
    dsimp [a]
    positivity
  have hEc := mul_le_mul_of_nonneg_left ((le_div_iff₀ hc).mpr (by
    simpa only [mul_comm c] using hCo)) ha
  calc
    _ ≤ a * ‖v‖^2 + K * ε^2 := by dsimp [a]; nlinarith only [hY]
    _ ≤ a * (⟪S t v,v⟫_ℝ / c) + K*ε^2 := add_le_add_right hEc _
    _ = _ := by dsimp [a,v]; ring

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.weighted_difference_energy_slope
