import MHDFourCusp.PrefixRecoveryInverse
import MHDFourCusp.RecoveryActualUnits

/-! The unit-amplitude estimate is applied on the same Ready prefix as
the original recovered equation. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open MHD.PressureRows (Chart)
open MHD.PressureEnergy (Box)

theorem prefix_unit_inverse {i : Family} {κ H : ℝ}
    (hr : LowRadius i κ H) (R : ℝ) :
    ∃ B > (0:ℝ), ∀ z : Q, z ∈ rangeSet κ R →
      |((symbols (fixedSelection i).e).coeff z).J *
        ((symbols (fixedSelection i).e).coeff z).σ| ≤ allowance i →
      ‖Recovery.solve ((symbols (fixedSelection i).e).coeff z)‖ ≤ B := by
  obtain ⟨s, _, M, L, test⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) R
  obtain ⟨B, C, b⟩ := hr.toRadius.recovery (zero_lt_one : 0 < (1:ℝ)) test
  have he : branch i 1 = (fixedSelection i).e := by simp [branch, PressureRows.Eigen.scaled]
  refine ⟨B,b.bound,fun z hz hs => ?_⟩
  rw [← he] at hs ⊢
  exact (b.solve_bound z hz hs).2

theorem prefix_recovery_geometry_units {i : Family} {κ HR R : ℝ}
    (hr : LowRadius i κ HR) :
    ∃ B > (0:ℝ), ∀ {D D₂ A Λ : ℝ} {k : PrefixCosts i κ R D D₂ A Λ}
      {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c : ℝ},
      0 < ε → f.e = branch i ε → k.Ready ψ b f ε c →
      Recovery.Small b f (allowance i) →
      b.On (fun x => ∀ β : Word,
        Recovery.normalSq f β x ≤ B^2 *
          (Recovery.stateCost k.M k.H * (Top.current f (none :: β) .t x +
            ∑ j, Top.current f (sideIndex j :: β) .t x) +
           Recovery.geoCost k.M k.H * (∑ j, Geometry.current f (sideIndex j :: β) .t x) +
           Recovery.lowerSq f β x)) := by
  obtain ⟨B,hB,hunit⟩ := prefix_unit_inverse hr (R+1)
  refine ⟨B,hB,?_⟩
  intro D D₂ A Λ k ψ b f ε c he eq ready hsmall t ht y hy β
  let x := PressureEnergy.event t y
  let e := (fixedSelection i).e
  obtain ⟨hphys,hmem,_⟩ := ready.normalized t ht y hy
  have hs := hsmall t ht y hy
  have hcoeff : Top.c f x = (symbols (branch i ε)).coeff (state f x) := by
    change (f.frame x).coeff = _
    rw [← eq]
    exact (coeff_eq f.e (f.data x)).symm
  change |f.J x * (Top.c f x).σ| ≤ allowance i at hs
  have hshift : |((symbols (branch i ε)).coeff (state f x)).J *
        ((symbols (branch i ε)).coeff (state f x)).σ| ≤ allowance i := by
    rw [← hcoeff]
    exact hs
  obtain ⟨gap⟩ := hr.toRadius.inverse he _ hphys hshift
  rw [← hcoeff] at gap
  have hnormalized : |((symbols e).coeff (LowerMatrix.normalized ε (state f x))).J *
      ((symbols e).coeff (LowerMatrix.normalized ε (state f x))).σ| ≤ allowance i := by
    rw [← LowerMatrix.shift e ε (state f x)]
    exact hshift
  exact Recovery.actual_estimate_in_geometry_units he.ne' eq (ready.tube.smooth t ht y hy)
    (ready.tube.upper t ht y hy) k.constants.test hmem gap
    (hunit _ hmem hnormalized) β

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.prefix_recovery_geometry_units
