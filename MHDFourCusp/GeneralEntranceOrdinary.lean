import MHDFourCusp.GeneralEntrancePosition
import MHDFourCusp.HighEntrance
import MHDFourCusp.LowerMatrixTransport
import MHDFourCusp.TiltedMaterialShrinkTrace

/-!
# Unscaled state and graph estimates, retaining the quadratic weak gain
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryOrdinary) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Eigen Slopes Axis)
open PressureWord (Q)
open PressureWord.LowerMatrix (normalized units)
open MHDFourCusp.Terminal.EntranceCell.Dilation (Ordinary)
variable {K : Set Args} {e : Eigen} {j : ℕ}

theorem unscale_state (s : Σ₁) (he : ContDiffAt ℝ ∞ (s.packed e) s.target) :
    ContDiffAt ℝ ∞ (PressureWord.state (s.chart e)) s.target := by
  have eq : PressureWord.state (s.chart e) = normalized s.ε⁻¹ ∘ s.packed e := by
    funext x
    simp only [packed,Function.comp_apply,normalized,inv_inv,smul_inv_smul₀ s.pos.ne']
  rw [eq]
  exact (PressureWord.LowerMatrix.normalized_smooth s.ε⁻¹).contDiffAt.comp s.target he

theorem uniform_ordinary (c : PlaneBounds) (B : ℝ) (hk : j+1 ≤ k) (hN : j ≤ N)
    (hn : 51*(j+1)+3 ≤ n) (hJ : 1 < J) (h₂ : 2 ≤ k) (he : BranchOn i e K) :
    ∃ A ≥ (0:ℝ), ∀ s : Sample c i B J N k n, s.Both K →
      Ordinary (s.chart e) s.target j A ∧
      (∀ α : Word, α.length ≤ j → ‖(PressureWord.jet α (PressureWord.state (s.chart e)) s.target).2.2‖ ≤ A*s.ε^2) ∧
      ∀ α : Word, α.length ≤ j → ‖PressureWord.jet α (s.packed e) s.target‖ ≤ A := by
  let T := {s : Sample c i B J N k n // s.Both K}
  have h := normalized_words hk hN hn hJ h₂ he (σ := fun s : T => s.val)
    (fun s => s.property)
  have w := weak_scaled hk hN hn hJ h₂ he (σ := fun s : T => s.val)
    (fun s => s.property) (by decide : 1+1 ≤ 3)
  obtain ⟨L,hL,b⟩ := uniform_bound h
  obtain ⟨M,_,d⟩ := physical_scale
    (f := fun (s : T) y => (PressureWord.state (s.val.chart e) y).2.2)
    (fun s => pow_pos s.val.pos 2) w
  obtain ⟨P,_,a⟩ := position_bound c i B hk hN (show 3 ≤ n by omega) hJ h₂
  let A := max L (max M P)
  refine ⟨A,hL.trans (le_max_left _ _),?_⟩
  intro s hs
  have smooth := s.unscale_state (e := e) (h.1 ⟨s,hs⟩)
  have bound (α : Word) (hα : α.length ≤ j) :
      ‖PressureWord.jet α (s.packed e) s.target‖ ≤ A := (b ⟨s,hs⟩ α hα).trans (le_max_left _ _)
  refine ⟨⟨?_,fun α ha hp => (a s α ha hp).trans
    ((le_max_right _ _).trans (le_max_right _ _))⟩,?_,bound⟩
  · intro α ha
    have g := bound α ha
    change ‖PressureWord.jet α (fun y => units s.ε (PressureWord.state (s.chart e) y)) s.target‖ ≤ A at g
    rw [jet_linear smooth] at g
    exact (MaterialShrink.normalUnits_lower s.pos s.unit _).trans g
  · intro α ha
    let W : PressureWord.Q →L[ℝ] State × (Axis → State) :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have g := d ⟨s,hs⟩ α ha
    change ‖PressureWord.jet α (fun y => W (PressureWord.state (s.chart e) y)) s.target‖ ≤ M*s.ε^2 at g
    rw [jet_linear smooth] at g
    exact g.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (sq_nonneg _))

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.unscale_state
#print axioms MHDFourCusp.MHD.General.Entry.Sample.uniform_ordinary
