import MHDFourCusp.GeneralEntranceAttach

/-!
# A globally periodic representative of the actual pressure chart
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
local notation (name := entryRepresentative) "Σ₁" => Sample c i B J N k n

open FullBoundary (Development)
open PressureRows (Eigen Chart)
open Cartesian (longitudinal)
open Cusp.FullAtlas (time_event long_event event_coordinates)
open MHDFourCusp.Terminal (turn_event)
open MHDFourCusp.Cauchy (shift)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}

def cutPosition (s : Σ₁) (y : Point) : ℝ := by
  classical exact if Cartesian.time 2 y ∈ outerTimes s.t s.ε s.r ∧ |PressureRows.label y| < s.ρ/2
    then s.atlas y else PressureRows.label y

def full (s : Σ₁) (v : Development (Cauchy.problem S g)) (e : Eigen) : Chart :=
  ⟨world v,s.cutPosition,e.scaled s.principalScale⟩

theorem cut_germ (s : Σ₁) : s.cutPosition =ᶠ[𝓝 s.target] s.atlas := by
  have ht : ∀ᶠ y in 𝓝 s.target, Cartesian.time 2 y ∈ outerTimes s.t s.ε s.r :=
    (Cartesian.time 2).continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by rw [target,time_event]; exact s.time))
  have hl : ∀ᶠ y in 𝓝 s.target, |PressureRows.label y| < s.ρ/2 :=
    PressureRows.label.continuous.abs.continuousAt.eventually_lt continuousAt_const
      (by rw [target,PressureRows.label,long_event]; exact s.label)
  filter_upwards [ht.and hl] with y hy
  simp only [cutPosition,if_pos hy]

theorem Attached.cut_periodic {s : Σ₁} (h : s.Attached v) (j : Fin 2) (y : Point) :
    s.cutPosition (shift j y) = s.cutPosition y := by
  rw [← event_coordinates y]
  generalize Cartesian.time 2 y = t₀
  generalize Cartesian.longitudinal 2 y = l₀
  generalize FullAtlas.transverse y = θ₀
  rw [← turn_event]
  have he (γ : FullCover.Angles) :
      (Cartesian.time 2 (event t₀ l₀ γ) ∈ outerTimes s.t s.ε s.r ∧
      |PressureRows.label (event t₀ l₀ γ)| < s.ρ/2) ↔
      (t₀ ∈ outerTimes s.t s.ε s.r ∧ |l₀| < s.ρ/2) := by
    rw [time_event,PressureRows.label,long_event]
  by_cases a : t₀ ∈ outerTimes s.t s.ε s.r ∧ |l₀| < s.ρ/2
  · rw [cutPosition,cutPosition,if_pos ((he _).mpr a),if_pos ((he _).mpr a)]
    rw [atlas,locate_event,locate_event,s.ready.turn_mark h.repeats a.1 a.2.le]
  rw [cutPosition,cutPosition,if_neg (mt (he _).mp a),if_neg (mt (he _).mp a),
    PressureRows.label,long_event,long_event]

theorem graph_at (s : Σ₁) (hk : 2 ≤ k) {e : Eigen} (he : e.ℓ = coord p) :
    (s.chart e).graph s.target = s.physical :=
  (s.ready.inverse hk s.time s.label s.θ (s.chart e).e (s.signed he)).left

theorem Attached.germ {s : Σ₁} (h : s.Attached v) (hk : 2 ≤ k) {e : Eigen}
    (he : e.ℓ = coord p) : PressureWord.SameChartGerm (s.chart e) (s.full v e) s.target := by
  refine ⟨rfl,s.cut_germ,?_⟩
  change world v =ᶠ[𝓝 ((s.chart e).graph s.target)] s.V
  rw [s.graph_at hk he,h.field]
  exact world_germ v (h.inside s.actual) s.actual.1

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.cut_germ
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.cut_periodic
#print axioms MHDFourCusp.MHD.General.Entry.Sample.graph_at
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.germ
