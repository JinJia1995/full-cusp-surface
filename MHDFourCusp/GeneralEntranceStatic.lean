import MHDFourCusp.GeneralEntranceUnits

/-!
# Spectral balls and first derivatives before the energy order is chosen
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
local notation (name := entryStatic) "Σ₁" => Sample c i B J N k n

open PressureRows (Args Eigen Chart)
open PressureWord.LowerMatrix (normalized)
open PressureWord.Top.Joint.Cut (fieldDistance fieldDistance_le material_speed_radius_fields)
open PressureWord.SmallCoefficient (Low)
variable {e : Eigen} {u : State} {r : ℝ}

structure Static (q : Chart) (x : Point) (η D a : ℝ) (K : Set PressureWord.Q) : Prop where
  low : Low q x η D
  close : fieldDistance (q.U x) ≤ a/2
  tilt : ‖(PressureWord.state q x).2.1.2‖ ≤ 1/2
  speed : ∀ j, PressureEnergy.axis (q.U x) j ≤ 7/4
  region : Metric.closedBall (normalized η (PressureWord.state q x)) (η^4) ⊆ K

theorem Window.static (w : Window i e u r) (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J)
    (hk : 4 ≤ k) (hN : 3 ≤ N) (hn : 105 ≤ n) :
    ∃ D ≥ (0:ℝ), ∃ R : ℝ, ∀ a > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ s : Sample c i B J N k n, s.ε = ε → dist (background s.b) u ≤ r/4 →
      ∀ η ≥ ε, η ≤ 1 → η^4 ≤ r/8 → Static (s.chart e) s.target η D a (spectralSet u r R) := by
  obtain ⟨D,hD,low⟩ := w.low c hB hJ hk hN hn
  obtain ⟨A,_,est⟩ := w.estimates c B (j := 1) hJ (show 1+1 ≤ k by omega)
    (show 1 ≤ N by omega) (by omega) hn
  obtain ⟨l,hl,speed⟩ := material_speed_radius_fields
  refine ⟨D,hD,A+1,?_⟩
  intro a ha
  filter_upwards [low,est,eventually_small D (half_pos ha),eventually_small D hl,
    eventually_small D (half_pos zero_lt_one),eventually_small D
    (div_pos w.pos (by norm_num : (0:ℝ)<8))] with ε ok range tiny fast tilt small
  rintro s rfl hb η hη h₁ h₄
  have hb' : dist (background s.b) u ≤ r/2 := hb.trans (by linarith only [w.pos])
  obtain ⟨near,jetLow⟩ := ok s rfl hb'
  have fg : fieldDistance ((s.chart e).U s.target) ≤ D*s.ε := by
    refine (fieldDistance_le _ s.ready.inlet.hb).trans ?_
    rw [Prod.dist_eq,max_le_iff] at near
    exact near.1
  refine ⟨jetLow η hη,fg.trans tiny,?_,speed _ (fg.trans fast),?_⟩
  · rw [Prod.dist_eq,max_le_iff,dist_zero_right] at near
    exact near.2.trans tilt
  have cap : ‖normalized η (PressureWord.state (s.chart e) s.target)‖ ≤ A :=
    (normalized_anti s.pos hη _).trans (((range s rfl hb').2 [] (by decide)).1)
  apply spectral_ball cap _ h₄ (pow_le_one₀ (s.pos.le.trans hη) h₁)
  have dist₀ : dist (background s.b,(0 : PressureRows.Slopes)) (u,0) ≤ r/4 := by
    rw [Prod.dist_eq,dist_self,max_le_iff]
    exact ⟨hb,by linarith only [w.pos]⟩
  change dist (s.tiltedArgs s.target) (u,0) ≤ _
  exact (dist_triangle _ _ _).trans ((add_le_add near dist₀).trans (by linarith only [small]))

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Window.static
