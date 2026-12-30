import MHDFourCusp.PrefixRecoveryInverse
import MHDFourCusp.PressureCoreBadCost
import MHDFourCusp.SmallDensity

/-! The near-prefix residual bound gives the actual small shift in the
normal solve, with the unit compact constant chosen before amplitude. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open PressureRows (Chart)
open PressureEnergy (Box)

theorem prefix_shift_from_low {i : Family} {κ R D₀ D₂ A Λ : ℝ}
    {k : PrefixCosts i κ R D₀ D₂ A Λ}
    {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c C D : ℝ}
    (ready : k.Ready ψ b f ε c) (eq : f.e = branch i ε) (he : 0 < ε)
    (low : b.On (fun x => ‖(state f x).2.2‖ ≤ D * ε^2))
    (coeff : Products.Derivatives (rangeSet κ (R+1)) 0 C
      (CoreProjection.speedByResidual (fixedSelection i).e))
    (hsmall : C*D*ε ≤ allowance i) :
    Recovery.Small b f (allowance i) := by
  intro t ht z hz
  let x := PressureEnergy.event t z
  let e := (fixedSelection i).e
  let y := LowerMatrix.normalized ε (state f x)
  have hk : y ∈ rangeSet κ (R+1) := (ready.normalized t ht z hz).2.1
  have hc : Top.c f x = SmallFrozen.scaleCoeff ε ((symbols e).coeff y) :=
    SmallDensity.chart_coeff he.ne' eq (k.constants.test.regular _ hk)
  have hshift : f.J x * (Top.c f x).σ = CoreProjection.badScalar e y := by
    change (Top.c f x).J * (Top.c f x).σ = _
    rw [hc]
    rfl
  have hC : ‖CoreProjection.speedByResidual e y‖ ≤ C := by
    simpa only [norm_iteratedFDeriv_zero] using coeff.bound y hk 0 le_rfl
  have hh : ‖CoreProjection.hSlot y‖ ≤ D*ε := by
    change ‖ε⁻¹ • (state f x).2.2‖ ≤ D*ε
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he), inv_mul_le_iff₀ he]
    exact (low t ht z hz).trans_eq (by ring)
  rw [hshift, CoreProjection.badScalar_at, ← Real.norm_eq_abs]
  refine ((CoreProjection.speedByResidual e y).le_opNorm _).trans ?_
  exact (mul_le_mul hC hh (norm_nonneg _) coeff.pos).trans
    (by simpa only [mul_assoc] using hsmall)

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.prefix_shift_from_low
