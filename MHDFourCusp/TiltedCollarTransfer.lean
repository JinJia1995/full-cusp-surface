import MHDFourCusp.TiltedCollarSlice

/-!
# Simultaneous displacement and mixed word bounds on a tilted side

The same auxiliary ray controls the displacement needed at the fixed
walls and the derivatives needed on the transition region. The chart
under test only has to be regular on the particular ray up to the cut
under consideration.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology Fiber
open FullCover (Angles Slope)
open PressureRows (Chart)
open scoped ContDiff

variable {N : ℕ} {t₀ s d ε A C : ℝ} {y : Strip.Point 2}
  {q q₀ c : Chart} {w : Slope}

theorem SideRay.pulled_displacement (h : SideRay q₀ c y N ε t₀ C)
    (he : 0 < ε)
    (move : ∀ t ∈ Icc t₀ (t₀+6*ε^50), |c.Φ (atLabel t y)-q₀.Φ (atLabel t₀ y)| ≤ C*ε^41)
    (z : Angles) (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d)
    (hs : s ∈ Icc 0 (2*ε^50)) (row : q.e = q₀.e) (field : q.u = q₀.u)
    (start : q.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y))
    (regular : ∀ u ∈ Icc 0 s,
      Smooth q (entranceClock t₀ ε (torusProfile z d w) (atLabel u y))) :
    |q.Φ (entranceClock t₀ ε (torusProfile z d w) (atLabel s y))-q₀.Φ (atLabel t₀ y)| ≤
      C*ε^41 := by
  let F := entranceClock t₀ ε (torusProfile z d w)
  let p := fun u => F (atLabel u y)
  have hp : Continuous p := (entranceClock_smooth t₀ ε (torusProfile_smooth z d w)).continuous.comp
    ((continuous_id.smul continuous_const).add continuous_const)
  have ini : q.Φ (p 0) = c.Φ (p 0) := by
    simp only [p,F,entranceClock_zero]
    exact start.trans h.start.symm
  have side (u : ℝ) (hu : u ∈ Icc 0 s) : Smooth c (p u) := by
    obtain ⟨t,ht,eq⟩ := clock_range z he small hw (Icc_subset_Icc_right hs.2 hu) t₀ y
    change Smooth c (entranceClock t₀ ε (torusProfile z d w) (atLabel u y))
    rw [eq]
    exact h.regular t ht
  have germ := chart_overlap_germ hs.1 hp (congrArg _ (row.trans h.row.symm)) ini regular side
    (fun _ _ _ => Filter.Eventually.of_forall fun _ => congrFun (field.trans h.physical.symm) _)
  obtain ⟨t,ht,eq⟩ := clock_range z he small hw hs t₀ y
  change |q.Φ (p s)-q₀.Φ (atLabel t₀ y)| ≤ C*ε^41
  rw [germ.eq_of_nhds,show p s = atLabel t y from eq]
  exact move t ht

/-- The clocks and representatives are quantified after the bound. This
includes the flat clock by taking d = 0 and w = 0. -/
def OnCuts (q₀ : Chart) (y : Strip.Point 2) (N : ℕ) (t₀ ε C Y : ℝ) : Prop :=
  ∀ (z : Angles) (d : ℝ) (w : Slope), ε*d ≤ 1/12 → ‖w‖ ≤ d →
    ∀ s ∈ Icc 0 (2*ε^50), ∀ q : Chart, q.e = q₀.e → q.u = q₀.u →
      q.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y) →
      let F := entranceClock t₀ ε (torusProfile z d w)
      (∀ u ∈ Icc 0 s, Smooth q (F (atLabel u y))) →
      |q.Φ (F (atLabel s y))-q₀.Φ (atLabel t₀ y)| ≤ C*ε^41 ∧
      ∀ α : Word, 0 < α.length → α.length ≤ N →
        ‖jet α (state q ∘ F) (atLabel s y)‖ ≤ Y ∧
        ‖jet α (q.Φ ∘ F) (atLabel s y)‖ ≤ Y

theorem SideRay.onCuts (h : SideRay q₀ c y N ε t₀ C)
    (hN : 4 ≤ N) (he : ε ∈ Ioc (0:ℝ) 1) (short : 6*ε^50 ≤ 1/2)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (entry : Smooth q₀ (atLabel t₀ y))
    (initial : ∀ β : Word, 0 < β.length → β.length ≤ 2*N →
      ‖jet β (state q₀) (atLabel t₀ y)‖ ≤ A ∧ ‖jet β q₀.Φ (atLabel t₀ y)‖ ≤ A)
    (move : ∀ t ∈ Icc t₀ (t₀+6*ε^50), |c.Φ (atLabel t y)-q₀.Φ (atLabel t₀ y)| ≤ C*ε^41) :
    OnCuts q₀ y N t₀ ε C (uniformClockCost N (wordPrice N A C)) := by
  intro z d w small hw s hs q row field start F regular
  exact ⟨h.pulled_displacement he.1 move z small hw hs row field start regular,
    h.pulled_words hN he short hA hC entry initial z small hw hs row field start regular⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.SideRay.pulled_displacement
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.SideRay.onCuts
