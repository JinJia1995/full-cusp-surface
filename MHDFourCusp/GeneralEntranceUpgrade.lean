import MHDFourCusp.GeneralEntranceAccess

/-!
# Full smoothness on the same charts for the approximating solutions
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}

open Cusp FullBoundary FullAtlas Regional
open CartesianEnergy (clock)
open PressureRows (db)
open Divergence (Field)
open Comparison (NearFaces Cylinder)
open MHDFourCusp.Terminal (LevelMap)
variable {V : Field} {k n : ℕ} {θ : FullCover.Angles}

open PressureRows (pressureX jetAt)

open Cusp.Cartesian
open PressureRows (forward)
open MHDFourCusp.Terminal (graph_coordinates)

open PressureRows (Eigen)

open MHDFourCusp.Terminal (turn turn_event event_graph event_label locationLine)
open MHDFourCusp.Cauchy (shift)

variable {S : Set State} {g : Cauchy.Datum} {v₀ : Development (Cauchy.problem S g)}
    {E : Eigen} {X Y : Divergence.Point} {G : ℝ} {f : PressureRows.Chart}


theorem PhysicalInverse.smooth_upgrade (h : PhysicalInverse f z X Y G k)
    (hu : ContDiffAt ℝ ∞ f.u X) :
    ContDiffAt ℝ ∞ f.Φ Y ∧ ContDiffAt ℝ ∞ f.U Y := by
  obtain ⟨ψ,hψ,hs⟩ := PressureRows.Chart.inverse_of_smooth f.e (f.e.ℓ z) (by decide)
    hu h.positive.ne'
  have he := h.atPoint.unique (ψ := ψ) hs.continuousAt hψ.anchor hψ.coordinate
  have hh := hs.congr_of_eventuallyEq he.symm
  rw [h.right] at hh
  have ht : ContDiffAt ℝ ∞ f.graph Y :=
    contDiffAt_id.add ((hh.sub PressureRows.label.contDiff.contDiffAt).smul contDiffAt_const)
  rw [← h.left] at hu
  exact ⟨hh,hu.comp Y ht⟩

variable (h : Access c i b ε w r ρ B J t a x d R U z v₀ N k n)
include h

theorem Access.upgrade (signed : E.ℓ = Pressure.row (ε*gauge i b))
    (sm : ∀ X ∈ Cylinder c.W ε t x, ContDiffAt ℝ ∞ v₀.sol X)
    (hu : u ∈ outerTimes t ε r) (hl : |l| < ρ/2) (θ : FullCover.Angles) :
    let f := sectionChart i b ε a r ρ d U z v₀.sol E
    ContDiffAt ℝ ∞ f.Φ (event u l θ) ∧ ContDiffAt ℝ ∞ f.U (event u l θ) := by
  have inv := h.ready.inverse h.second hu hl θ E signed
  apply inv.smooth_upgrade
  exact sm _ (h.ready.inlet.point_mem hu
    ((h.ready.locate hu hl.le θ).1.trans h.ready.width.2) θ)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PhysicalInverse.smooth_upgrade
#print axioms MHDFourCusp.MHD.General.Access.upgrade
