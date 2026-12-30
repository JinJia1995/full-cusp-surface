import MHDFourCusp.GeneralEntranceBaseState
import MHDFourCusp.GeneralEntranceAxis

/-!
# Uniform positive order estimates for the physical ray map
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
local notation (name := entryTravel) "Σ₁" => Sample c i B J N k n

def position (s : Σ₁) := s.ray ∘ planeProj
def travel (s : Σ₁) := changeAxis s.position

theorem travel_map (s : Σ₁) : s.travel s.raw = s.physical := by
  rw [travel,raw,change_event,position,Function.comp_apply,planeProj_event]
  rfl

theorem lift_germ (s : Σ₁) : planeLift s.U ∘ s.travel = s.basic := by
  funext y
  rw [Function.comp_apply,travel,change_coordinates,planeLift_event]
  rfl

theorem local_ray (s : Σ₁) : Mixed.Local s.ray (planeProj s.raw) := by
  rw [s.proj]; exact s.smooth_ray

theorem position_local (s : Σ₁) : ∀ᶠ y in 𝓝 s.raw, ContDiffAt ℝ ∞ s.position y :=
  (planeProj.continuous.continuousAt.eventually s.local_ray).mono fun _ h =>
    h.comp _ planeProj.contDiff.contDiffAt

theorem velocity (s : Σ₁) : step none s.position =ᶠ[𝓝 s.raw] eigenvalue i ∘ s.basic := by
  have eq := proj_step s.local_ray none
  rw [planeProj_time] at eq
  have hy : ∀ᶠ q in 𝓝 (planeProj s.raw), Commuted.D (1,0) s.ray q =
      eigenvalue i (s.state q) := by
    rw [s.proj]; exact s.reached.characteristic.flow
  exact eq.trans (planeProj.continuous.continuousAt.eventually hy)

theorem axis_words (j : Index) :
    SmoothJetBound raw N (fun s : Σ₁ => step j s.position) := by
  cases j with
  | none =>
    have v : SmoothJetBound raw (N+1) (fun s : Σ₁ => eigenvalue i ∘ s.basic) :=
      base_words.comp c.compact state_mem fun _ h => eigenvalue_smooth i (c.zone h).1
    exact v.reduce.germ velocity
  | some j =>
    refine Fin.cases ?_ (fun j => ?_) j
    · refine spacing_words.germ ?_
      intro s
      simpa only [planeProj_long] using proj_step s.local_ray (some 0)
    · apply (SmoothJetBound.const (0:ℝ)).germ
      intro s
      simpa only [planeProj_trans,Commuted.D,Function.comp_def,map_zero] using
        proj_step s.local_ray (some j.succ)

theorem travel_positive : PositiveJetBound raw (N+1) (travel : Σ₁ → Point → Point) :=
  change_positive position_local axis_words

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.travel_map
#print axioms MHDFourCusp.MHD.General.Entry.Sample.lift_germ
#print axioms MHDFourCusp.MHD.General.Entry.Sample.local_ray
#print axioms MHDFourCusp.MHD.General.Entry.Sample.position_local
#print axioms MHDFourCusp.MHD.General.Entry.Sample.velocity
#print axioms MHDFourCusp.MHD.General.Entry.Sample.axis_words
#print axioms MHDFourCusp.MHD.General.Entry.Sample.travel_positive
