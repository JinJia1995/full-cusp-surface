import FriedrichsEnergyTime
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Cusp.LocalConstruction
open scoped InnerProductSpace
variable {H I : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Energy derivative at every jet, then summed before applying the
scalar continuation argument. Coercivity controls every jet simultaneously. -/
theorem summed_weighted_energy_bound
    (s : Finset I) (W : I → ℝ → H) (P R : I → H)
    {S : ℝ → H →L[ℝ] H} {S' : H →L[ℝ] H} {t : ℝ}
    (hS : HasDerivAt S S' t)
    (hW : ∀ j ∈ s, HasDerivAt (W j) (-P j + R j) t)
    (hSym : ∀ v w, ⟪S t v,w⟫_ℝ = ⟪v,S t w⟫_ℝ)
    {c D K ρ F T : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hCo : ∀ v, c * ‖v‖^2 ≤ ⟪S t v,v⟫_ℝ)
    (hD : ‖S'‖ ≤ D) (hSB : ‖S t‖ ≤ K)
    (hP : ∀ j ∈ s, |⟪S t (W j t),P j⟫_ℝ| ≤ ρ * ‖W j t‖^2)
    (hR : ∀ j ∈ s, ‖R j‖ ≤ F)
    (hT : (∑ j ∈ s, ⟪S t (W j t), W j t⟫_ℝ) ≤ c*T) :
    |deriv (fun τ => ∑ j ∈ s, ⟪S τ (W j τ), W j τ⟫_ℝ) t| ≤
      (D + 2*ρ) * (∑ j ∈ s, ‖W j t‖^2) + s.card * (2*K*F*(1+T)) := by
  classical
  let w := fun j => W j t
  let g := fun j => ⟪S' (w j),w j⟫_ℝ + 2*⟪S t (w j),-P j+R j⟫_ℝ
  have hd : HasDerivAt (fun τ => ∑ j ∈ s, ⟪S τ (W j τ), W j τ⟫_ℝ) (∑ j ∈ s, g j) t :=
    HasDerivAt.sum (fun j hj => weighted_energy_hasDerivAt hS (hW j hj) hSym)
  have hpw (j : I) (hj : j ∈ s) : ‖w j‖ ≤ 1+T := by
    have hnon (k : I) : 0 ≤ ⟪S t (w k),w k⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg _)).trans (hCo (w k))
    have hs : c * ‖w j‖^2 ≤ c*T := (hCo _).trans
      ((Finset.single_le_sum (fun k _ => hnon k) hj).trans hT)
    have hs' : ‖w j‖^2 ≤ T := le_of_mul_le_mul_left hs hc
    nlinarith [sq_nonneg (‖w j‖-1)]
  have hb (j : I) (hj : j ∈ s) :
      |g j| ≤ (D+2*ρ)*‖w j‖^2+2*K*F*(1+T) := by
    have h₁ : |⟪S' (w j),w j⟫_ℝ| ≤ D*‖w j‖^2 := calc
      _ ≤ ‖S' (w j)‖*‖w j‖ := abs_real_inner_le_norm _ _
      _ ≤ (D*‖w j‖)*‖w j‖ :=
        mul_le_mul_of_nonneg_right (((S').le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
    have h₂ : |⟪S t (w j), R j⟫_ℝ| ≤ K*F*(1+T) := calc
      _ ≤ ‖S t (w j)‖*‖R j‖ := abs_real_inner_le_norm _ _
      _ ≤ (K*‖w j‖)*F := mul_le_mul
        (((S t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hSB (norm_nonneg _)))
        (hR j hj) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
      _ = (K*F)*‖w j‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw j hj) (mul_nonneg hK hF)
    calc
      |g j| ≤ |⟪S' (w j),w j⟫_ℝ| +
          2*(|⟪S t (w j),P j⟫_ℝ| + |⟪S t (w j),R j⟫_ℝ|) := by
        dsimp [g]
        rw [inner_add_right, inner_neg_right]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ _ := by linarith only [h₁,h₂,hP j hj]
  rw [hd.deriv]
  calc
    _ ≤ ∑ j ∈ s, |g j| := by simpa only [Real.norm_eq_abs] using (norm_sum_le s g)
    _ ≤ ∑ j ∈ s, ((D+2*ρ)*‖w j‖^2+2*K*F*(1+T)) := Finset.sum_le_sum hb
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul, w]

/-- Keep the square root of the common energy bound. This is needed
for high-order propagation, where the bound itself is not fixed. -/
theorem summed_weighted_energy_sqrt_bound
    (s : Finset I) (W : I → ℝ → H) (P R : I → H)
    {S : ℝ → H →L[ℝ] H} {S' : H →L[ℝ] H} {t : ℝ}
    (hS : HasDerivAt S S' t)
    (hW : ∀ j ∈ s, HasDerivAt (W j) (-P j + R j) t)
    (hSym : ∀ v w, ⟪S t v,w⟫_ℝ = ⟪v,S t w⟫_ℝ)
    {c D K ρ F T : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hF : 0 ≤ F)
    (hCo : ∀ v, c * ‖v‖^2 ≤ ⟪S t v,v⟫_ℝ)
    (hD : ‖S'‖ ≤ D) (hSB : ‖S t‖ ≤ K)
    (hP : ∀ j ∈ s, |⟪S t (W j t),P j⟫_ℝ| ≤ ρ * ‖W j t‖^2)
    (hR : ∀ j ∈ s, ‖R j‖ ≤ F)
    (hT : (∑ j ∈ s, ⟪S t (W j t), W j t⟫_ℝ) ≤ c*T) :
    |deriv (fun τ => ∑ j ∈ s, ⟪S τ (W j τ), W j τ⟫_ℝ) t| ≤
      (D + 2*ρ) * (∑ j ∈ s, ‖W j t‖^2) + s.card * (2*K*F*(Real.sqrt T)) := by
  classical
  let w := fun j => W j t
  let g := fun j => ⟪S' (w j),w j⟫_ℝ + 2*⟪S t (w j),-P j+R j⟫_ℝ
  have hd : HasDerivAt (fun τ => ∑ j ∈ s, ⟪S τ (W j τ), W j τ⟫_ℝ) (∑ j ∈ s, g j) t :=
    HasDerivAt.sum (fun j hj => weighted_energy_hasDerivAt hS (hW j hj) hSym)
  have hpw (j : I) (hj : j ∈ s) : ‖w j‖ ≤ Real.sqrt T := by
    have hnon (k : I) : 0 ≤ ⟪S t (w k),w k⟫_ℝ :=
      (mul_nonneg hc.le (sq_nonneg _)).trans (hCo (w k))
    have hs : c * ‖w j‖^2 ≤ c*T := (hCo _).trans
      ((Finset.single_le_sum (fun k _ => hnon k) hj).trans hT)
    have hs' : ‖w j‖^2 ≤ T := le_of_mul_le_mul_left hs hc
    exact (Real.le_sqrt (norm_nonneg _) ((sq_nonneg _).trans hs')).2 hs'
  have hb (j : I) (hj : j ∈ s) :
      |g j| ≤ (D+2*ρ)*‖w j‖^2+2*K*F*(Real.sqrt T) := by
    have h₁ : |⟪S' (w j),w j⟫_ℝ| ≤ D*‖w j‖^2 := calc
      _ ≤ ‖S' (w j)‖*‖w j‖ := abs_real_inner_le_norm _ _
      _ ≤ (D*‖w j‖)*‖w j‖ :=
        mul_le_mul_of_nonneg_right (((S').le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
    have h₂ : |⟪S t (w j), R j⟫_ℝ| ≤ K*F*(Real.sqrt T) := calc
      _ ≤ ‖S t (w j)‖*‖R j‖ := abs_real_inner_le_norm _ _
      _ ≤ (K*‖w j‖)*F := mul_le_mul
        (((S t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hSB (norm_nonneg _)))
        (hR j hj) (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))
      _ = (K*F)*‖w j‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpw j hj) (mul_nonneg hK hF)
    calc
      |g j| ≤ |⟪S' (w j),w j⟫_ℝ| +
          2*(|⟪S t (w j),P j⟫_ℝ| + |⟪S t (w j),R j⟫_ℝ|) := by
        dsimp [g]
        rw [inner_add_right, inner_neg_right]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        apply add_le_add_left
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
      _ ≤ _ := by linarith only [h₁,h₂,hP j hj]
  rw [hd.deriv]
  calc
    _ ≤ ∑ j ∈ s, |g j| := by simpa only [Real.norm_eq_abs] using (norm_sum_le s g)
    _ ≤ ∑ j ∈ s, ((D+2*ρ)*‖w j‖^2+2*K*F*(Real.sqrt T)) := Finset.sum_le_sum hb
    _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum, nsmul_eq_mul, w]

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.summed_weighted_energy_bound

#print axioms Cusp.LocalConstruction.summed_weighted_energy_sqrt_bound
