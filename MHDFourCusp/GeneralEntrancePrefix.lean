import MHDFourCusp.GeneralEntranceSolution

/-!
# A nontrivial physical prefix in the same development as the pressure derivatives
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
local notation (name := entryPrefix) "Σ₁" => Sample c i B J N k n

open FullBoundary (Development)
open PressureRows (Eigen)
open PressureWord (Smooth)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open MHDFourCusp.Terminal.EntranceCell.Compression (physicalPrefixes)
open MHDFourCusp.Terminal.ClockVariation (space_event box_shift)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r δ : ℝ}

theorem face_later (s : Σ₁) (hd : 0 < δ) : (s.face hd).start < (s.face hd).stop := by
  change s.t - s.ε^50 < s.t-7*s.ε^50/8
  linarith only [pow_pos s.pos 50]

theorem face_time (s : Σ₁) (hd : 0 < δ) {t : ℝ}
    (h : t ∈ Icc (s.face hd).start (s.face hd).stop) : t ∈ outerTimes s.t s.ε s.r := by
  refine ⟨s.ready.entry.1.trans_le h.1,h.2.trans_lt ?_⟩
  change s.t - 7*s.ε^50/8 < s.t - s.ε^50/2
  linarith only [pow_pos s.pos 50]

structure Start (s : Σ₁) (v : Development (Cauchy.problem S g)) (e : Eigen)
    {δ : ℝ} (hd : 0 < δ) : Prop where
  physical : (s.face hd).stop ∈ physicalPrefixes (Cauchy.problem S g) (s.face hd) (s.full v e)
  matched : MatchesFace (s.face hd) (s.chart e) (s.face hd) (s.full v e)
  position : ∀ y ∈ Icc (s.face hd).lo (s.face hd).hi,
    (s.full v e).Φ =ᶠ[𝓝 (PressureEnergy.event (s.face hd).start y)] (s.chart e).Φ
  smooth : (s.face hd).On (Smooth (s.full v e))

theorem Window.start (w : Window i e u r) (c : PlaneBounds) (B : ℝ) (N : ℕ)
    (hJ : 1 < J) (hk : 2 ≤ k) (hn : 2 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ s : Sample c i B J N k n, s.ε = ε →
      dist (background s.b) u ≤ r/2 → ∀ {δ : ℝ} (hd : 0 < δ), δ < s.ρ/2 →
      ∀ {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)},
      s.Attached v → s.Start v e hd := by
  filter_upwards [fit_window c i B N hJ hk hn w.pos] with ε fit
  rintro s rfl hb δ hd hr S g v h
  let b := s.face hd
  let f := s.full v e
  have onBox (t) (ht : t ∈ Icc b.start b.stop) (y) (hy : y ∈ Icc b.lo b.hi) :
      let x := PressureEnergy.event t y
      Smooth f x ∧ f.graph x ∈ v.dom ∧ f.u =ᶠ[𝓝 (f.graph x)] v.sol ∧
        PressureWord.state f =ᶠ[𝓝 x] PressureWord.state (s.chart e) := by
    let tv := s.face_time hd ht
    have lab := (s.face_mem hd hy).trans_lt hr
    let a := s.atPoint tv lab (fun j => y j.succ)
    rw [space_event]
    exact (h.atPoint tv lab _).full_at hk w (fit a rfl u hb)
  have sm : b.On (Smooth f) := fun t ht y hy => (onBox t ht y hy).1
  refine ⟨⟨b.time,⟨sm,fun _ _ _ _ => contDiffAt_id,?_,?_⟩,?_⟩,
    ⟨rfl,rfl,fun y hy => (onBox b.start (left_mem_Icc.mpr b.time) y hy).2.2.2⟩,?_,sm⟩
  · intro j y
    change world v (y+b.shift j) = world v y
    rw [show b.shift j = _ from box_shift s.ε s.t hd j]
    exact world_periodic v j y
  · intro j y
    change s.cutPosition (y+b.shift j) = s.cutPosition y
    rw [show b.shift j = _ from box_shift s.ε s.t hd j]
    exact h.cut_periodic j y
  · intro t ht y
    have a := (onBox t ht y y.property).2
    exact ⟨v,a.1,a.2.1⟩
  · intro y hy
    rw [s.face_target hd hr y hy]
    exact (s.onFace hd hr y hy).cut_germ

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.face_later
#print axioms MHDFourCusp.MHD.General.Entry.Sample.face_time
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Window.start
