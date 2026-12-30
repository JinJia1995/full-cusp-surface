import MHDFourCusp.GeneralFormationMainTheorem
import MHDFourCusp.FormationGeometry

/-!
# The initial slice, pairwise disjointness and extrema on the torus
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureEnergy (Point Space)
open MHDFourCusp.Cauchy (SurfaceData Height TorusPeriodic)
open PressureWord.Top.Joint.Fiber (PencilBounds coreWidth coreWidth_pos)
open CartesianEnergy.Sobolev (H embed representative lift surface)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ l : ℝ}
    {τ x : Family → ℝ} {T Y : SurfaceData} {R : Height} {i j : Family}
    {φ : ℝ → State} {C : Set (PencilBounds × IncomingBounds)} {m N P : ℕ}
    {prior : Family → Family → Prop}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100

theorem cauchy_value {ξ : Space → State}
    (u : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))) (s : ℝ) (z : Angles) :
    u.sol (event 0 s z) = background β + ε • φ s + ξ (Cartesian.joinSpace 2 (s,z)) := by
  rw [u.trace _ (FullAtlas.time_event 0 s z),Cauchy.initial_value]
  simp only [cauchyDatum,CartesianEnergy.asDatum,datum,data,Cartesian.joinSpace_zero]

theorem RoofResult.disjoint (h : RoofResult v β ε ρ d d₀ τ x T Y R) :
    Pairwise (fun i j => Disjoint (surface T Y i) (surface T Y j)) := by
  have less (i j : Family) (hij : i.index < j.index) (y z : Angles) : Y i y < Y j z := by
    have gap := h.separation i j hij y z
    linarith only [gap,abs_nonneg (T i y-T j z)]
  intro i j hij
  rw [Set.disjoint_left]
  rintro _ ⟨y,rfl⟩ ⟨z,eq⟩
  have same : Y j z = Y i y := by
    simpa only [FullAtlas.long_event] using congrArg (Cartesian.longitudinal 2) eq
  have diff : i.index ≠ j.index := fun a => hij (Family.index_injective a)
  rcases lt_or_gt_of_ne diff with lt | gt
  · exact (less i j lt y z).ne' same
  · exact (less j i gt z y).ne same

theorem RoofResult.gap (h : RoofResult v β ε ρ d d₀ τ x T Y R)
    (lt : ∀ y z, T i y < T j z) :
    ∃ y z, (∀ w, T i w ≤ T i y) ∧ T i y < T j z ∧ (∀ w, T j z ≤ T j w) := by
  obtain ⟨_,y,up⟩ := (h.time i).extremal (h.location i).smooth.continuous
  obtain ⟨z,_,low⟩ := (h.time j).extremal (h.location j).smooth.continuous
  exact ⟨y,z,fun a => (up a).2,lt y z,fun a => (low a).1⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.cauchy_value
#print axioms MHDFourCusp.MHD.General.Comparison.RoofResult.disjoint
#print axioms MHDFourCusp.MHD.General.Comparison.RoofResult.gap
