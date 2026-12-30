import MHDFourCusp.GeneralEntranceFamily
import MHDFourCusp.EntranceLabels

/-!
# The physical base points of the three-dimensional pressure level map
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


def outerTimes (t ε r : ℝ) := Ioo (t-r) (t-ε^50/2)

def surfacePoint (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (θ : FullCover.Angles) (q : Point) :=
  event q.1 (planePosition i b ε a r d U z q) θ

def physicalLevel (i : Family) (b ε a r : ℝ) (d : Localization.Profile) (U : Profile)
    (z : State) (V : Field) (θ : FullCover.Angles) (u m : ℝ) :=
  Pressure.row (ε*gauge i b) (V (surfacePoint i b ε a r d U z θ (u,m))-z)

/-- Local comparison on just one plateau, centered at a physical tip. -/
def Plateau (k n : ℕ) (ε W t x : ℝ) (U : Profile) (V : Field) :=
  ∀ q ∈ Cylinder W ε t x, ContDiffAt ℝ k V q ∧
    ∀ α : PressureWord.Word, α.length ≤ k → ‖PressureWord.jet α (V-planeLift U) q‖ ≤ ε^n

theorem inside_time (he : 0 < ε) (hu : u ∈ outerTimes t ε r)
    (hm : |m| < pressureWidth J r) : (u,m) ∈ opening J r t :=
  ⟨⟨hu.1,hu.2.trans (sub_lt_self _ (half_pos (pow_pos he 50)))⟩,hm⟩

variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.point_mem (hu : u ∈ outerTimes t ε r) (hm : |m| < pressureWidth J r)
    (θ : FullCover.Angles) :
    surfacePoint i b ε a r d U z θ (u,m) ∈ Cylinder c.W ε t x := by
  have ev := h.original (inside_time h.band.amplitude hu hm)
  have pos := (h.band.strip u
    ⟨(sub_le_sub_left h.radius.2 _).trans hu.1.le,
      hu.2.trans (sub_lt_self _ (half_pos (pow_pos h.band.amplitude 50)))⟩ _ ev.1).1
  change 0 < Cartesian.time 2 _ ∧ Cartesian.time 2 _ < t-ε^50/2 ∧
    |Cartesian.longitudinal 2 _-x| ≤ c.W
  unfold surfacePoint
  simp only [time_event,long_event]
  exact ⟨pos,hu.2,ev.2.2.2.2.2.le⟩

theorem Inlet.surface_derivative (hq : (u,m) ∈ opening J r t) (θ : FullCover.Angles) :
    HasDerivAt (fun y => surfacePoint i b ε a r d U z θ (u,y))
      (planeGap i b ε a r d U z (u,m) • db) m := by
  have hx : HasDerivAt (fun y => planePosition i b ε a r d U z (u,y))
      (planeGap i b ε a r d U z (u,m)) m :=
    ((h.smooth hq).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt m
      ((hasDerivAt_const m u).prodMk (hasDerivAt_id m))
  exact ((hx.smul_const db).const_add (u • Cartesian.e (n := 2) none)).add_const (liftY θ)

theorem Inlet.base_level (hq : (u,m) ∈ opening J r t) (θ : FullCover.Angles) :
    physicalLevel i b ε a r d U z (planeLift U) θ u m = m := by
  unfold physicalLevel surfacePoint
  rw [planeLift_event]
  exact h.pressure_value hq

theorem Inlet.base_smooth (hq : q ∈ opening J r t) (θ : FullCover.Angles) :
    ContDiffAt ℝ ∞ (planeLift U) (surfacePoint i b ε a r d U z θ q) := by
  unfold planeLift
  refine ContDiffAt.comp _ ?_ planeProj.contDiff.contDiffAt
  unfold surfacePoint
  rw [planeProj_event]
  exact (h.bg.smooth _ (h.original hq).2.1.below).self_of_nhds

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.inside_time
#print axioms MHDFourCusp.MHD.General.Inlet.point_mem
#print axioms MHDFourCusp.MHD.General.Inlet.surface_derivative
#print axioms MHDFourCusp.MHD.General.Inlet.base_level
#print axioms MHDFourCusp.MHD.General.Inlet.base_smooth
