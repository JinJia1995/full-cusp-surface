import MHDFourCusp.PlaneEndpoint

/-!
# Pointwise sign conditions for families of terminal expansions

The parameter-dependent choices implicit in DerivativeControl.signs
are exposed as two numerical inequalities. Both have a strict margin
at zero amplitude, so a common threshold can later be chosen.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7800
namespace MHDFourCusp.Localization.Profile
open Set Filter Topology FirstContact
noncomputable section

variable {d : Profile} {S : Set ℝ} {η K D δ r ε T : ℝ}
  {U : Set (ℝ × ℝ)} {J X v G A : Scalar}

theorem DerivativeControl.signs_at (h : d.DerivativeControl S K)
    (hD : 0 ≤ D) (hr : d.Narrow K r) (he : 0 < ε) (hs : ε ≤ 1)
    (ha : d.secondCost K D δ * ε ≤ d.curvature/4) (hb : (D+K)*ε ≤ d.k/4) :
    ∀ a ∈ S, |a-d.a₀| ≤ r →
      (∀ t H, |t-d.time ε| ≤ δ → d.Second D ε t a H →
        d.curvature/2 ≤ H ∧ H ≤ 3*d.curvature/2) ∧
      (∀ H, d.TimeRate D ε a H → ε*d.k/2 ≤ -H ∧ -H ≤ 3*ε*d.k/2) := by
  have hK := h.bound
  have ht := d.minimum.time_pos
  intro a has har
  constructor
  · intro t H htime hH
    have hh := (h.second has hD he hs htime hH).trans
      ha
    have hl := mul_le_mul_of_nonneg_left ((h.P''.diff _ has _ h.center).trans
      (mul_le_mul_of_nonneg_left har hK.le)) ht.le
    have hl' : |d.τ * deriv (deriv d.P) a - d.curvature| ≤ d.curvature/4 := by
      rw [curvature, ← mul_sub,abs_mul,abs_of_pos ht]
      exact hl.trans (by rw [← mul_assoc]; exact hr.2)
    constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2,
      (abs_le.mp hl').1, (abs_le.mp hl').2]
  · intro H hH
    have ht' := h.rate has hD he hs hH
    have hh := hb
    have hl := (h.P.diff _ has _ h.center).trans ((mul_le_mul_of_nonneg_left har hK.le).trans hr.1)
    have hl' : |H + ε*d.k| ≤ ε*d.k/2 := by
      have hs' : |ε*(d.P a-d.P d.a₀)| ≤ ε*(d.k/4) := by
        rw [abs_mul,abs_of_pos he]
        exact mul_le_mul_of_nonneg_left hl he.le
      have hg := (abs_add_le _ _).trans (add_le_add ht' hs')
      rw [show H - ε*d.P a + ε*(d.P a - d.P d.a₀) = H + ε*d.k by unfold k; ring] at hg
      exact hg.trans (by linarith only [mul_le_mul_of_nonneg_left hh he.le])
    constructor <;> linarith only [(abs_le.mp hl').1, (abs_le.mp hl').2]

end
end MHDFourCusp.Localization.Profile
#print axioms MHDFourCusp.Localization.Profile.DerivativeControl.signs_at
