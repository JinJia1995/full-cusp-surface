import MHDFourCusp.GeneralEntranceTrueGap
import MHDFourCusp.EntrancePeriodic

/-!
# Periodicity of physical positions, pulled states and pressure spacing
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


def Repeats (V : Field) (W ε t x : ℝ) : Prop :=
  ∀ j : Fin 2, ∀ X ∈ Cylinder W ε t x, V (shift j X) = V X

def Cyclic (f : PressureRows.Chart) (u l : ℝ) : Prop :=
  ∀ θ j, f.Φ (event u l (turn j θ)) = f.Φ (event u l θ) ∧
    f.U (event u l (turn j θ)) = f.U (event u l θ) ∧
    f.J (event u l (turn j θ)) = f.J (event u l θ)

variable (h : Prepared c i b ε w r ρ B J t a x d R U z V N k n)
include h

theorem Prepared.turn_mark (loop : Repeats V c.W ε t x)
    (hu : u ∈ outerTimes t ε r) (hl : |l| ≤ ρ/2) (θ : FullCover.Angles) (j : Fin 2) :
    oldMark i b ε a r ρ d U z V (turn j θ) u l = oldMark i b ε a r ρ d U z V θ u l := by
  have old := h.locate hu hl θ
  have other := h.locate hu hl (turn j θ)
  apply old.2.2.2 _ other.1.le
  have shift₁ := loop j _ (h.inlet.point_mem hu (other.1.trans h.width.2) θ)
  simp only [surfacePoint] at shift₁
  apply Eq.trans _ other.2.1
  simp only [physicalLevel,surfacePoint,turn_event,shift₁]

theorem Prepared.member (hk : 2 ≤ k) (hu : u ∈ outerTimes t ε r) (hl : |l| < ρ/2)
    (θ : FullCover.Angles) (E : Eigen) (signed : E.ℓ = Pressure.row (ε*gauge i b)) :
    let f := sectionChart i b ε a r ρ d U z V E
    f.graph (event u l θ) ∈ Cylinder c.W ε t x := by
  intro f
  rw [show f.graph (event u l θ) = _ from (h.inverse hk hu hl θ E signed).left]
  exact h.inlet.point_mem hu ((h.locate hu hl.le θ).1.trans h.width.2) θ

theorem Prepared.periodic (hk : 2 ≤ k) (loop : Repeats V c.W ε t x)
    (hu : u ∈ outerTimes t ε r) (hl : |l| < ρ/2)
    (E : Eigen) (signed : E.ℓ = Pressure.row (ε*gauge i b)) :
    Cyclic (sectionChart i b ε a r ρ d U z V E) u l := by
  let f := sectionChart i b ε a r ρ d U z V E
  intro θ j
  have he (a' : ℝ) (ha : |a'| < ρ/2) :
      locationLine f u (turn j θ) a' = locationLine f u θ a' := by
    change General.locate i b ε a r ρ d U z V _ = General.locate i b ε a r ρ d U z V _
    rw [locate_event,locate_event,h.turn_mark loop hu ha.le]
  have hh : locationLine f u (turn j θ) =ᶠ[𝓝 l] locationLine f u θ :=
    (continuousAt_id.abs.eventually_lt continuousAt_const hl).mono fun a ha => he _ ha
  have one : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast h.order
  have hd (v : FullCover.Angles) : HasDerivAt (locationLine f u v) (f.J (event u l v)) l :=
    ((h.inverse hk hu hl v E signed).smooth.differentiableAt one).hasFDerivAt.comp_hasDerivAt l
      (event_label u l v)
  refine ⟨he l hl,?_,(hd _).deriv.symm.trans (hh.deriv_eq.trans (hd _).deriv)⟩
  have h₀ : f.graph (event u l (turn j θ)) = shift j (f.graph (event u l θ)) := by
    rw [event_graph,event_graph,he l hl,turn_event]
  change V (f.graph _) = V (f.graph _)
  rw [h₀]
  exact loop j _ (h.member hk hu hl θ E signed)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Prepared.turn_mark
#print axioms MHDFourCusp.MHD.General.Prepared.member
#print axioms MHDFourCusp.MHD.General.Prepared.periodic
