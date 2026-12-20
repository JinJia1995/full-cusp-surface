import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Cusp.LocalConstruction
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J]

theorem exact_pair_hasDerivAt
    (W : ℝ → E) (B : ℝ → E →L[ℝ] E) {t : ℝ}
    (w' : E) (b' : E →L[ℝ] E)
    (hW : HasDerivAt W w' t) (hB : HasDerivAt B b' t)
    (hSym : ∀ x y, ⟪B t x,y⟫_ℝ = ⟪x,B t y⟫_ℝ) :
    HasDerivAt (fun s => ⟪W s,B s (W s)⟫_ℝ)
      (2 * ⟪W t,B t w'⟫_ℝ + ⟪W t,b' (W t)⟫_ℝ) t := by
  have h := HasDerivAt.inner ℝ hW (hB.clm_apply hW)
  convert h using 1
  rw [inner_add_right, ← real_inner_comm w' (B t (W t)), hSym (W t) w']
  ring

/-- Pointwise symmetric energy balance for one differentiated equation.
The derivative falling on the highest spatial jet has been put entirely
into the flux. This identity also applies after multiplying by a cutoff. -/
theorem exact_jet_balance
    (W : E) (B Bt : E →L[ℝ] E) (A Cx : J → E →L[ℝ] E)
    (Wt R : E) (Wx : J → E)
    (hEq : Wt + ∑ j, A j (Wx j) = R) :
    2 * ⟪W,B Wt⟫_ℝ + ⟪W,Bt W⟫_ℝ +
        ∑ j, (2 * ⟪W,B (A j (Wx j))⟫_ℝ + ⟪W,Cx j W⟫_ℝ) =
      2 * ⟪W,B R⟫_ℝ + ⟪W,Bt W⟫_ℝ + ∑ j, ⟪W,Cx j W⟫_ℝ := by
  have h := congrArg (fun v => ⟪W,B v⟫_ℝ) hEq
  simp only [map_add, map_sum, inner_add_right, inner_sum] at h
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exact_pair_hasDerivAt
#print axioms Cusp.LocalConstruction.exact_jet_balance

namespace Cusp.LocalConstruction
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J]

/-- Young's inequality closes the cutoff residual with the squares of
the differentiated state and its lower-order forcing. -/
theorem exact_jet_residual_bound
    (W R : E) (B Bt : E →L[ℝ] E) (C Cx : J → E →L[ℝ] E)
    (χ : ℝ) (χx : J → ℝ) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1) {K : ℝ}
    (hK : 0 ≤ K) (hB : ‖B‖ ≤ K) (hBt : ‖Bt‖ ≤ K)
    (hC : ∀ j, ‖C j‖ ≤ K) (hCx : ∀ j, ‖Cx j‖ ≤ K)
    (hχx : ∀ j, |χx j| ≤ K) :
    |χ * (2 * ⟪W,B R⟫_ℝ + ⟪W,Bt W⟫_ℝ + ∑ j, ⟪W,Cx j W⟫_ℝ)
        + ∑ j, χx j * ⟪W,C j W⟫_ℝ| ≤
      (2*K + (Fintype.card J : ℝ)*(K+K^2)) * ‖W‖^2 + K*‖R‖^2 := by
  have hb (T : E →L[ℝ] E) (hT : ‖T‖ ≤ K) (a b : E) :
      |⟪a,T b⟫_ℝ| ≤ K * (‖a‖ * ‖b‖) := by
    calc
      _ ≤ ‖a‖ * ‖T b‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖a‖ * (K * ‖b‖) := mul_le_mul_of_nonneg_left
        ((T.le_opNorm b).trans (mul_le_mul_of_nonneg_right hT (norm_nonneg b))) (norm_nonneg a)
      _ = _ := by ring
  have hd (T : E →L[ℝ] E) (hT : ‖T‖ ≤ K) : |⟪W,T W⟫_ℝ| ≤ K * ‖W‖^2 := by
    simpa only [pow_two] using hb T hT W W
  have hpair : |2 * ⟪W,B R⟫_ℝ| ≤ K * (‖W‖^2 + ‖R‖^2) := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (2:ℝ) by norm_num)]
    have hp := hb B hB W R
    have hy := mul_nonneg hK (sq_nonneg (‖W‖-‖R‖))
    nlinarith
  have hs₁ : |∑ j, ⟪W,Cx j W⟫_ℝ| ≤ (Fintype.card J : ℝ) * (K * ‖W‖^2) := by
    calc
      _ ≤ ∑ j, |⟪W,Cx j W⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : J, K * ‖W‖^2 := Finset.sum_le_sum fun j _ => hd _ (hCx j)
      _ = _ := by simp [nsmul_eq_mul]
  have hs₂ : |∑ j, χx j * ⟪W,C j W⟫_ℝ| ≤ (Fintype.card J : ℝ) * (K^2 * ‖W‖^2) := by
    calc
      _ ≤ ∑ j, |χx j * ⟪W,C j W⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : J, K^2 * ‖W‖^2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact (mul_le_mul (hχx j) (hd _ (hC j)) (abs_nonneg _) hK).trans_eq (by ring)
      _ = _ := by simp [nsmul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hχ]
  have hmain := mul_le_of_le_one_left
    (abs_nonneg (2 * ⟪W,B R⟫_ℝ + ⟪W,Bt W⟫_ℝ + ∑ j, ⟪W,Cx j W⟫_ℝ)) hχ'
  have hadd := (abs_add_le (2 * ⟪W,B R⟫_ℝ + ⟪W,Bt W⟫_ℝ) (∑ j, ⟪W,Cx j W⟫_ℝ)).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add hpair (hd _ hBt))) hs₁)
  calc
    _ ≤ _ := add_le_add (hmain.trans hadd) hs₂
    _ = _ := by ring

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exact_jet_residual_bound
