import MHDFourCusp.FormationPosition
import MHDFourCusp.GeneralStripRows

/-!
# High angular regularity of the impact position
-/
set_option autoImplicit false
set_option maxHeartbeats 530000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof
open scoped ContDiff

variable {n : ℕ} {r δ : ℝ} {L Y : Angles → ℝ} {Φ : X → ℝ}
variable {P₀ : Problem 2 State} {u : Development P₀} {i : Family} {b : Budget}
    {k M ε A H K l H' V t₀ : ℝ} {T : Angles → ℝ}
    {F : X → Q} {G : X → X →L[ℝ] Q}
variable {e₀ : PressureRows.Eigen} {U₀ : State} {d₀ : ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

theorem BranchIncomingAt.improve (h : BranchIncomingAt e₀ U₀ d₀ u i b k M ε A H K l H' V t₀ T Y Φ F G L)
    (he : 0 < ε) (hk : 0 < k) (rowOK : BranchRow e₀ U₀ M ε)
    (hn : 1 ≤ n) (st : ContDiff ℝ n T)
    (cost : ContDiffOn ℝ n G (closedStrip (-(ε^8)) (ε^8) (ε^50/16))) :
    Improved n ε T Y L Φ F := by
  obtain ⟨sl,st'⟩ := h.gain he hk hn st cost
  obtain ⟨sf,sp,back⟩ := h.1.recover rowOK st' cost
  have hd : 0 < ε^50/16 := by positivity
  have label (z) := (h.clock_law he hk (st.differentiable (by exact_mod_cast hn)) z).1
  have zero (z) : fderivWithin ℝ Φ (closedStrip (-(ε^8)) (ε^8) (ε^50/16)) (0,z,L z) ea = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,coef,_⟩ := h.2 z
    exact (h.1.2.2.1 (0,z,L z) ⟨⟨neg_lt_zero.mpr hd,le_rfl⟩,label z⟩).1.trans coef.1
  have sy := (position_gain (Y := Y) hn hd sl label sp (fun z => (h.2 z).2.2.1) zero).1
  exact ⟨sl,st',sy,sf,sp,back⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.BranchIncomingAt.improve
