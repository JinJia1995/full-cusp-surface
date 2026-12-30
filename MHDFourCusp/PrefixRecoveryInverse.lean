import MHDFourCusp.RecoverySolveNormalized
import MHDFourCusp.EntranceCellRecovery
import MHDFourCusp.PrefixCoreCosts

/-! The actual normal-inverse constant can be fixed on the normalized
compact range before choosing a small amplitude. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord ClockVariation
open MHD.PressureRows (Chart)
open MHD.PressureEnergy (Box)

theorem prefix_uniform_normal_inverse {i : Family} {κ H : ℝ}
    (hr : LowRadius i κ H) (R : ℝ) :
    ∃ B > (0:ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ z : Q, z ∈ rangeSet κ R → LowerMatrix.normalized ε z ∈ rangeSet κ R →
        |((symbols (branch i ε)).coeff z).J * ((symbols (branch i ε)).coeff z).σ| ≤
          allowance i →
        Nonempty (Normal.Gap ((symbols (branch i ε)).coeff z)) ∧
          ‖Recovery.solve ((symbols (branch i ε)).coeff z)‖ ≤ B := by
  obtain ⟨s,_,M,L,test⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) R
  obtain ⟨B,C,b⟩ := hr.toRadius.recovery (zero_lt_one : 0 < (1:ℝ)) test
  refine ⟨B,b.bound,?_⟩
  intro ε he hu z hz hzn hshift
  let y := LowerMatrix.normalized ε z
  have hq : SmallFrozen.scaleQ ε y = z := by
    rcases z with ⟨u,j,h⟩
    unfold y LowerMatrix.normalized SmallFrozen.scaleQ
    dsimp only
    rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]
  have heq : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  have hreg : (symbols (fixedSelection i).e).RegularAt y := by
    rw [← heq]
    exact test.regular _ hzn
  have hc : (symbols (branch i ε)).coeff z =
      SmallFrozen.scaleCoeff ε ((symbols (branch i 1)).coeff y) := by
    rw [heq,← hq]
    exact SmallFrozen.coeff_scale he.ne' hreg
  have hs : |((symbols (branch i 1)).coeff y).J * ((symbols (branch i 1)).coeff y).σ| ≤
      allowance i := by
    rw [hc] at hshift
    exact hshift
  refine ⟨?_,?_⟩
  · exact hr.toRadius.inverse he z hz hshift
  · rw [hc]
    exact (Recovery.solve_scaleCoeff_le he hu _).trans (b.solve_bound y hzn hs).2

/-- The constant in the actual prefix bound is independent of its
length, cutoff and minimum spacing. -/
theorem prefix_uniform_normal_inverse_on_ready {i : Family} {κ H : ℝ}
    (hr : LowRadius i κ H) (R : ℝ) :
    ∃ B > (0:ℝ), ∀ {D D₂ A Λ : ℝ} {k : PrefixCosts i κ R D D₂ A Λ}
      {ψ : ℝ → ℝ} {b : Box} {f : PressureRows.Chart} {ε c : ℝ},
        0 < ε → ε ≤ 1 → f.e = branch i ε → k.Ready ψ b f ε c →
        Recovery.Small b f (allowance i) →
        b.On (fun x => Nonempty (Normal.Gap (Top.c f x)) ∧
          ‖Recovery.solve (Top.c f x)‖ ≤ B) := by
  obtain ⟨B,hB,h⟩ := prefix_uniform_normal_inverse hr (R+1)
  refine ⟨B,hB,?_⟩
  intro D D₂ A Λ k ψ b f ε c he hu eq ready small s hs z hz
  obtain ⟨phys,normed,_⟩ := ready.normalized s hs z hz
  have shift := small s hs z hz
  have hcoeff : Top.c f (PressureEnergy.event s z) =
      (symbols (branch i ε)).coeff (state f (PressureEnergy.event s z)) := by
    change (f.frame (PressureEnergy.event s z)).coeff = _
    rw [← eq]
    exact (coeff_eq f.e (f.data (PressureEnergy.event s z))).symm
  change |f.J (PressureEnergy.event s z) * (Top.c f (PressureEnergy.event s z)).σ| ≤ allowance i at shift
  rw [hcoeff] at shift ⊢
  exact h ε he hu _ phys normed shift

end MHDFourCusp.Terminal.EntranceCell

#print axioms MHDFourCusp.Terminal.EntranceCell.prefix_uniform_normal_inverse

#print axioms MHDFourCusp.Terminal.EntranceCell.prefix_uniform_normal_inverse_on_ready
