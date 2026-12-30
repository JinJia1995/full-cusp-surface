import MHDFourCusp.GeneralEntranceValues
import MHDFourCusp.EntranceGluing

/-!
# Unique physical position of each perturbed pressure level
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


/-- The unperturbed pressure coordinate of the perturbed physical point.
Uniqueness on the full interval is part of `Prepared.locate`. -/
def oldMark (i : Family) (b ε a r ρ : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (V : Field) (θ : FullCover.Angles) (u l : ℝ) :=
  Classical.epsilon fun m => |m| ≤ ρ ∧ physicalLevel i b ε a r d U z V θ u m = l

def locate (i : Family) (b ε a r ρ : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (V : Field) (X : Divergence.Point) :=
  planePosition i b ε a r d U z
    (time 2 X,oldMark i b ε a r ρ d U z V (FullAtlas.transverse X) (time 2 X) (PressureRows.label X))

theorem locate_event (i : Family) (b ε a r ρ : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (V : Field) (θ : FullCover.Angles) (u l : ℝ) :
    locate i b ε a r ρ d U z V (event u l θ) =
      planePosition i b ε a r d U z (u,oldMark i b ε a r ρ d U z V θ u l) := by
  simp [locate,PressureRows.label]

variable (h : Prepared c i b ε w r ρ B J t a x d R U z V N k n)
include h

theorem Prepared.locate (hu : u ∈ outerTimes t ε r) (hl : |l| ≤ ρ/2) (θ : FullCover.Angles) :
    let m := oldMark i b ε a r ρ d U z V θ u l
    |m| < ρ ∧ physicalLevel i b ε a r d U z V θ u m = l ∧ |m-l| ≤ levelError J ε n ∧
    ∀ y, |y| ≤ ρ → physicalLevel i b ε a r d U z V θ u y = l → y = m := by
  intro m
  obtain ⟨v,hv,he,hδ,uni⟩ := (h.levels hu θ).unique hl
  have hh : |m| ≤ ρ ∧ physicalLevel i b ε a r d U z V θ u m = l :=
    Classical.epsilon_spec (show ∃ y, |y| ≤ ρ ∧ physicalLevel i b ε a r d U z V θ u y = l
      from ⟨v,hv.le,he⟩)
  rw [uni _ hh.1 hh.2]
  exact ⟨hv,he,hδ,uni⟩

theorem Prepared.place_cont (hu : u ∈ outerTimes t ε r) :
    ContinuousOn (fun m => planePosition i b ε a r d U z (u,m)) (Icc (-ρ) ρ) := by
  intro m hm
  have hq := inside_time h.inlet.band.amplitude hu ((abs_le.mpr hm).trans_lt h.width.2)
  exact ((h.inlet.smooth hq).1.continuousAt.comp (f := fun v : ℝ => (u,v))
    (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt

theorem Prepared.place_strict (hu : u ∈ outerTimes t ε r) :
    StrictMonoOn (fun m => planePosition i b ε a r d U z (u,m)) (Icc (-ρ) ρ) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.place_cont hu) ?_
  intro m hm
  have hq := inside_time h.inlet.band.amplitude hu
    ((abs_le.mpr (show m ∈ Icc (-ρ) ρ from interior_subset hm)).trans_lt h.width.2)
  have hx : HasDerivAt (fun y => planePosition i b ε a r d U z (u,y))
      (planeGap i b ε a r d U z (u,m)) m :=
    ((h.inlet.smooth hq).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt m
      ((hasDerivAt_const m u).prodMk (hasDerivAt_id m))
  exact (h.inlet.spacing_pos hq).trans_eq hx.deriv.symm

theorem Prepared.ends (hu : u ∈ outerTimes t ε r) (hm : |m| ≤ ρ) :
    ContinuousAt (fun s => planePosition i b ε a r d U z (s,m)) u :=
  (h.inlet.smooth (inside_time h.inlet.band.amplitude hu
    (hm.trans_lt h.width.2))).1.continuousAt.comp (f := fun v : ℝ => (v,m))
      (continuousAt_id.prodMk_nhds continuousAt_const)

theorem Prepared.inner (hu : u ∈ outerTimes t ε r) (hm : |m| < ρ) :
    let f := planePosition i b ε a r d U z
    f (u,m) ∈ Ioo (f (u,-ρ)) (f (u,ρ)) := by
  have hh := neg_le_self h.width.1.le
  have hx := abs_le.mp hm.le
  exact ⟨h.place_strict hu (left_mem_Icc.mpr hh) hx (abs_lt.mp hm).1,
    h.place_strict hu hx (right_mem_Icc.mpr hh) (abs_lt.mp hm).2⟩

theorem Prepared.pin (hu : u ∈ outerTimes t ε r) (hl : |l| ≤ ρ/2) (θ : FullCover.Angles)
    (hy : y ∈ Icc (planePosition i b ε a r d U z (u,-ρ)) (planePosition i b ε a r d U z (u,ρ)))
    (hp : Pressure.row (ε*gauge i b) (V (event u y θ)-z) = l) :
    General.locate i b ε a r ρ d U z V (event u l θ) = y := by
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc (neg_le_self h.width.1.le) (h.place_cont hu) hy
  have hm : physicalLevel i b ε a r d U z V θ u v = l := by
    change planePosition i b ε a r d U z (u,v) = y at eq
    simp only [physicalLevel,surfacePoint,eq]
    exact hp
  rw [locate_event,← (h.locate hu hl θ).2.2.2 v (abs_le.mpr hv) hm]
  exact eq

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.locate_event
#print axioms MHDFourCusp.MHD.General.Prepared.locate
#print axioms MHDFourCusp.MHD.General.Prepared.place_cont
#print axioms MHDFourCusp.MHD.General.Prepared.place_strict
#print axioms MHDFourCusp.MHD.General.Prepared.ends
#print axioms MHDFourCusp.MHD.General.Prepared.inner
#print axioms MHDFourCusp.MHD.General.Prepared.pin
