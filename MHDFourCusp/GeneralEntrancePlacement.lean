import MHDFourCusp.GeneralEntranceLongitude
import MHDFourCusp.GeneralEntranceUniformWords

/-!
# Recovering the plane longitude at a moving pressure label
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
local notation (name := entryPlacement) "Σ₁" => Sample c i B J N k n

theorem near_tip (s : Sample c i B J N k n) (last : s.t-s.u = s.ε^50)
    (hl : |s.l| ≤ s.ε^25) :
    |s.cutPosition s.target-s.x| + s.ε^49 ≤ (B*(movement B J*3)+3)*s.ε^25 := by
  have h := (s.ready.locate s.time s.label.le s.θ).2.2.1.trans
    (s.accurate.drift s.pos s.time)
  change |s.m-s.l| ≤ s.ε^2*(s.t-s.u) at h
  rw [last,← pow_add] at h
  have aux := pow_le_pow_of_le_one s.pos.le s.unit (show 25 ≤ 2+50 by decide)
  have bound : |s.m| ≤ 2*s.ε^25 := by
    linarith only [abs_sub_abs_le_abs_sub s.m s.l,hl,h,aux]
  have small : |s.a₀-s.a| ≤ movement B J*(3*s.ε^25) := by
    apply (s.ready.inlet.original_distance s.old).trans
    apply mul_le_mul_of_nonneg_left _ s.ready.inlet.movement_pos.le
    change |s.m| + s.ε^2*(s.t-s.u) ≤ _
    rw [last,← pow_add]
    linarith only [bound,aux]
  have cost := s.label_travel.trans (mul_le_mul_of_nonneg_left small s.ready.inlet.price.le)
  have eq : s.cutPosition s.target = s.ray (s.u,s.a₀) := by
    rw [s.cut_germ.eq_of_nhds,atlas,target,locate_event]
    rfl
  rw [eq]
  have time := s.tip_travel
  rw [last] at time
  have small₁ := pow_le_pow_of_le_one s.pos.le s.unit (show 25 ≤ 50 by decide)
  have small₂ := pow_le_pow_of_le_one s.pos.le s.unit (show 25 ≤ 49 by decide)
  linarith only [cost,time,small₁,small₂,abs_sub_le (s.ray (s.u,s.a₀)) (s.ray (s.u,s.a)) s.x]

theorem placement (B J : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (s : Sample c i B J N k n), s.ε = ε →
    ∀ {δ : ℝ} (hd : 0 < δ), δ < s.ρ/2 →
      let b := s.face hd
      ∀ y ∈ Icc b.lo b.hi, |y 0| ≤ ε^25 →
        |s.cutPosition (PressureEnergy.event b.start y)-s.x| + ε^49 ≤ ε^24 := by
  filter_upwards [eventually_small (B*(movement B J*3)+3) zero_lt_one] with ε h
  rintro s rfl δ hd hr b y hy small
  rw [s.face_target hd hr y hy]
  have cost := (s.onFace hd hr y hy).near_tip (sub_sub_cancel _ _) small
  apply cost.trans
  change (B*(movement B J*3)+3)*s.ε^25 ≤ s.ε^24
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_pos s.pos 24).le h

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.near_tip
#print axioms MHDFourCusp.MHD.General.Entry.Sample.placement
