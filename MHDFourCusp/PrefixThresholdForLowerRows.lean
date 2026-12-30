import MHDFourCusp.PrefixCoreCosts
import MHDFourCusp.LowerProjectedReady

/-! The lower-row bound L₂ is an independent constant, not the
normalized normal-matrix coefficient bound k.L. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set MHD MHD.PressureWord
open ClockVariation
open PressureRows (Chart)
open PressureEnergy (Box)
open scoped ContDiff

/-- The fixed test chooses the lower-row cost before the multiplier
profile, using the same envelope that Ready will supply later. -/
structure PrefixRowCost (i : Family) (κ R D A : ℝ) where
  L₂ : ℝ
  large : 1 ≤ L₂
  on_normalized : ∀ {b : Box} {f : PressureRows.Chart} {ε : ℝ},
    0 < ε → ε ≤ 1 → f.e = (fixedSelection i).e.scaled ε → b.On (Smooth f) →
    LowerMatrix.Normalized b f (rangeSet κ (R+1)) (max D (A+1)) ε →
    b.On (fun x => LowerRows.Bounds f x L₂)

theorem prefix_row_cost {i : Family} {κ H : ℝ}
    (hr : LowRadius i κ H) (R D A : ℝ) :
    Nonempty (PrefixRowCost i κ R D A) := by
  obtain ⟨s,hu,_⟩ := hr.toRadius.region (zero_lt_one : 0 < (1:ℝ)) (R+1)
  have he : branch i 1 = (fixedSelection i).e := by simp [branch,PressureRows.Eigen.scaled]
  rw [he] at s
  have hreg (z : Q) (hz : z ∈ rangeSet κ (R+1)) :=
    s.smooth z (s.inside hz)
  have hs : ∀ z ∈ rangeSet κ (R+1), ContDiffAt ℝ ∞ Top.form z := by
    intro z hz
    exact (metric_smooth (hu z hz)).comp z contDiffAt_id.fst
  obtain ⟨L₂,hL₂,hb⟩ := LowerTest.row_on_normalized_prefix (D := max D (A+1))
    s.compact hreg hs
  exact ⟨⟨L₂,hL₂,hb⟩⟩

namespace PrefixRowCost
theorem on_ready {i : Family} {κ R D D₂ A Λ : ℝ}
    (r : PrefixRowCost i κ R D A) {k : PrefixCosts i κ R D D₂ A Λ}
    {b : Box} {f : PressureRows.Chart} {ε c : ℝ} {ψ : ℝ → ℝ} (ready : k.Ready ψ b f ε c)
    (he : 0 < ε) (hε : ε ≤ 1) (heq : f.e = (fixedSelection i).e.scaled ε) :
    b.On (fun x => LowerRows.Bounds f x r.L₂) :=
  r.on_normalized he hε heq ready.tube.smooth ready.normalized
end PrefixRowCost

namespace PrefixCoreCosts
variable {i : Family} {κ R D D₂ A : ℝ}
variable (b : PrefixCoreCosts i κ R D D₂ A)

theorem forProjectedRows (N : ℕ) (C L₂ : ℝ) :
    ∃ k : PrefixCosts i κ R D D₂ A (LowerTest.projectedLevel N C L₂ b.M b.H),
      k.S = b.S ∧ k.M = b.M ∧ k.H = b.H ∧ k.G = b.G ∧ k.L = b.L ∧
      LowerTest.projectedLevel N C L₂ k.M k.H =
        LowerTest.projectedLevel N C L₂ b.M b.H := by
  obtain ⟨k,hS,hM,hH,hG,hL⟩ :=
    b.atThreshold (LowerTest.projectedLevel N C L₂ b.M b.H)
  exact ⟨k,hS,hM,hH,hG,hL,by rw [hM,hH]⟩

end PrefixCoreCosts
end MHDFourCusp.Terminal.EntranceCell
