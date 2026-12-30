import MHDFourCusp.TiltedContactColumn
import MHDFourCusp.EntranceCellPeriodic

/-!
# Passage from a pressure representative to the exact physical column

Membership, smoothness and all Cartesian derivatives are transported
by the same integral period. The global periodic extension is used
only between two positive-time physical germs of the given solution.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Axis)
open CartesianEnergy (perturbedProblem)
open Terminal.EntranceCell (physical_germ physical_periodic)
open scoped ContDiff

private theorem regular_shift {f : Point → State} {v : Point} (hp : Function.Periodic f v) :
    Function.Periodic (fun p => ContDiffAt ℝ ∞ f p) v := by
  intro p
  have pull {x w : Point} (per : Function.Periodic f w) (sm : ContDiffAt ℝ ∞ f (x+w)) :
      ContDiffAt ℝ ∞ f x := by
    have h := sm.comp x (f := fun z => z+w) (contDiffAt_id.add contDiffAt_const)
    change ContDiffAt ℝ ∞ (fun z => f (z+w)) x at h
    rwa [funext per] at h
  exact propext ⟨pull hp,fun h => pull hp.neg (by simpa using h)⟩

private theorem word_shift {f : Point → State} {v : Point} (hp : Function.Periodic f v)
    (α : Word) : Function.Periodic (jet α f) v := by
  induction α generalizing f with
  | nil => exact hp
  | cons i α ih =>
    rw [jet_cons]
    apply ih
    intro x
    change fderiv ℝ f (x + v) (Cartesian.e i) = fderiv ℝ f x (Cartesian.e i)
    rw [← fderiv_comp_add_right v,funext hp]

theorem angular_words {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {z : Angles} {p : Point}
    (phase : ∀ j : Fin 2, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = p (some j.succ)-z j)
    (mem : p ∈ u.dom) (pos : 0 < Cartesian.time 2 p) {f : Point → State}
    (same : f =ᶠ[𝓝 p] u.sol) (sm : ContDiffAt ℝ ∞ f p) :
    let v := event (Cartesian.time 2 p) (Cartesian.longitudinal 2 p) z
    v ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol v ∧
      ∀ α : Word, jet α u.sol v = jet α f p := by
  intro v
  let g := Terminal.EntranceCell.physical u
  have per (j : Axis) : Function.Periodic g ((2*Real.pi) • Cartesian.e (some j.succ)) :=
    physical_periodic u j
  have member : v ∈ u.dom :=
    Eq.mp (angle_transfer (fun x => x ∈ u.dom)
      (fun j x => propext (u.periodic j x)) phase) mem
  have l : g =ᶠ[𝓝 p] f := (physical_germ u mem pos).trans same.symm
  have r : g =ᶠ[𝓝 v] u.sol := physical_germ u member (by
    unfold v
    rw [FullAtlas.time_event]
    exact pos)
  have smooth : ContDiffAt ℝ ∞ g v :=
    Eq.mp (angle_transfer (fun x => ContDiffAt ℝ ∞ g x)
      (fun j => regular_shift (per j)) phase) (sm.congr_of_eventuallyEq l)
  refine ⟨member,smooth.congr_of_eventuallyEq r.symm,?_⟩
  intro α
  exact (jet_congr r.symm α).self_of_nhds.trans
    ((angle_transfer (jet α g) (fun j => word_shift (per j) α) phase).symm.trans
      (jet_congr l α).self_of_nhds)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.angular_words
