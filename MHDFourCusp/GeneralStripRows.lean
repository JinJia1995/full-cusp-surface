import MHDFourCusp.FormationRows
import MHDFourCusp.GeneralStripClock
import MHDFourCusp.GeneralStripContinuity

/-!
# Smooth pressure rows on the closed limiting chart
-/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureWord (Q symbol_regular)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof
open PressureWord.Top.Joint.Fiber.Lifted (row row_smooth readSpacing)

open scoped ContDiff

variable {T : Angles → ℝ} {n : ℕ}
variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
    {k M ε A H K l H' V t₀ : ℝ} {Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → Q} {G : X → X →L[ℝ] Q}
variable {e₀ : PressureRows.Eigen} {U₀ : State} {d₀ : ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

open PressureWord.Top.Joint.Fiber (BranchBounds)
def BranchRow (e₀ : PressureRows.Eigen) (U₀ : State) (M ε : ℝ) : Prop :=
  ∀ q : Q, dist (pressureArgs q) (U₀,0) ≤ (1+M)*ε →
    ContDiffAt ℝ ∞ (row (e₀.scaled ε)) q

theorem regular_row_at (M : ℝ) {R H : ℝ} (hR : 0 < R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e : PressureRows.Eigen} {U : State}, BranchBounds e U R H →
      BranchRow e U M ε := by
  filter_upwards [small_entry (1+M) hR] with ε fee e U branch q h
  have ok := branch.spectral _ (Metric.mem_closedBall.mpr
    (h.trans (fee.le.trans (half_le_self hR.le))))
  exact (row_smooth (symbol_regular (b := e.scaled ε) (z := q) ok.domain ok.speed
    (ok.vector.const_smul ε)))

theorem BranchChart.recover (h : BranchChart e₀ U₀ d₀ u i b k M ε T Y L Φ F G)
    (rowOK : BranchRow e₀ U₀ M ε) (st : ContDiff ℝ (n+1 : ℕ) T)
    (cost : ContDiffOn ℝ n G (closedStrip (-(ε^8)) (ε^8) (ε^50/16))) :
    let W := closedStrip (-(ε^8)) (ε^8) (ε^50/16)
    ContDiffOn ℝ (n+1 : ℕ) F W ∧ ContDiffOn ℝ (n+1 : ℕ) Φ W ∧
    ContDiffOn ℝ (n+1 : ℕ) (F ∘ since T) (past T (-(ε^8)) (ε^8) (ε^50/16)) ∧
    ContDiffOn ℝ (n+1 : ℕ) (Φ ∘ since T) (past T (-(ε^8)) (ε^8) (ε^50/16)) := by
  intro W
  obtain ⟨sp,sf,_,_,_,axis,_⟩ := h.1
  have field : ContDiffOn ℝ (n+1 : ℕ) F W :=
    FiniteLimit.recover st (sf.differentiableOn (by decide)) cost
      (fun y hy p => ((axis y hy).2 p).2)
  have rows : ContDiffOn ℝ n (fun y => row (e₀.scaled ε) (F y)) W := by
    intro y hy
    have sm := rowOK (F y) (axis y hy).1
    exact (sm.of_le (show (n : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)).comp_contDiffWithinAt y
      ((field.of_le (by simp : (n : WithTop ℕ∞) ≤ ↑(n+1 : ℕ))) _ hy)
  have position := FiniteLimit.recover st (sp.differentiableOn (by decide)) rows
    (fun y hy p => ((axis y hy).2 p).1)
  exact ⟨field,position,field.comp (since_smooth st).contDiffOn (fun _ h => h),
    position.comp (since_smooth st).contDiffOn (fun _ h => h)⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.regular_row_at
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.BranchChart.recover
