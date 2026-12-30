import MHDFourCusp.TiltedContactTimes

/-!
# From the regular complement to the exact first slice

At the end of the complete half-open slabs the only absent points
are the contacts of the first family at their minimizing angles.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology Family
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event transverse event_coordinates)
open PressureRows (Chart)
open Cartesian (time longitudinal)
open MHDFourCusp.Cauchy (SurfaceData TimeOrder TorusPeriodic contacts Joined event_mem_iff)

variable {P : Problem 2 State} {u : Development P} {q : Family → Chart} {s : Family → ℝ}
    {ε K : ℝ} {T : Family → Angles → ℝ} {Y : Family → Angles → Point}

theorem FourGraphs.first_of_inside (g : FourGraphs u q s ε K T Y)
    (per : ∀ j, P.period j = 2*Real.pi) (start : ∀ i, 0 < s i)
    (through : ∀ p, 0 ≤ time 2 p → (∀ z, time 2 p ≤ s rightFast + T rightFast z) →
      p ∉ contacts (absoluteTime s T) (absolutePosition Y) → p ∈ u.dom) :
    let τ := absoluteTime s T
    let X := absolutePosition Y
    ∃ t > (0:ℝ), Joined.Minimum τ t ∧
      (∀ i y, t = τ i y → i = rightFast) ∧
      IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ time 2 p → time 2 p < b → p ∈ u.dom} t ∧
      ∀ x y, (event t x y ∉ u.dom ↔ ∃ i, t = τ i y ∧ x = X i y) ∧
        (event t x y ∉ u.dom ↔ t = τ rightFast y ∧ x = X rightFast y) := by
  intro τ X
  obtain ⟨t,ht,first,only,upper⟩ := g.first_excluded per start
  refine ⟨t,ht,first,only,⟨⟨ht.le,?_⟩,fun b hb => upper b hb.2⟩,?_⟩
  · intro p hp early
    refine through p hp (fun z => early.le.trans (first.1 rightFast z)) ?_
    rintro ⟨i,y,rfl⟩
    rw [FullAtlas.time_event] at early
    exact (not_lt_of_ge (first.1 i y)) early
  intro x y
  have eq : event t x y ∉ u.dom ↔ ∃ i, t = τ i y ∧ x = X i y := by
    rw [← event_mem_iff]
    refine ⟨fun no => Classical.byContradiction (fun miss => no (through _
      (by rw [FullAtlas.time_event]; exact ht.le)
      (fun z => by rw [FullAtlas.time_event]; exact first.1 _ z) miss)),
      fun inSet => (g.boundary_points per inSet).2⟩
  refine ⟨eq,eq.trans ⟨?_,fun pair => ⟨rightFast,pair⟩⟩⟩
  rintro ⟨i,e,f⟩
  exact (only i y e) ▸ (show t = τ i y ∧ x = X i y from ⟨e,f⟩)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.FourGraphs.first_of_inside
