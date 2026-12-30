import MHDFourCusp.TiltedCollarWords
import MHDFourCusp.TiltedChartUniformClock

/-!
# The actual pulled words on a transition ray

The auxiliary pressure chart is allowed to depend on the label. It
has a much weaker estimate than the target one, and it need not be the
representative used by the supremum of the positive prefixes. The
entrance, the physical chart and the clock are identified before use.
-/
set_option autoImplicit false
set_option maxRecDepth 7800
set_option maxHeartbeats 4000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber
open FullCover (Angles Slope)
open PressureRows (Chart)
open scoped ContDiff

variable {N : ℕ} {t₀ s d ε A C : ℝ} {y : Strip.Point 2}
  {q q₀ c : Chart} {w : Slope}

/-- A local inverse on the collar. No bound on the absolute position
or even on any word of order less than N after entry is required. -/
structure SideRay (q₀ c : Chart) (y : Strip.Point 2) (N : ℕ) (ε t₀ C : ℝ) : Prop where
  row : c.e = q₀.e
  physical : c.u = q₀.u
  start : c.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y)
  regular : ∀ t ∈ Icc t₀ (t₀+6*ε^50), Smooth c (atLabel t y)
  rough : ∀ t ∈ Icc t₀ (t₀+6*ε^50), ∀ β : Word, N ≤ β.length → β.length ≤ 2*N →
    ‖jet β (state c) (atLabel t y)‖ ≤ C/ε^(17*β.length+8) ∧
    ‖jet β c.Φ (atLabel t y)‖ ≤ C/ε^(17*β.length+8)

theorem clock_range (z : Angles) (he : 0 < ε) (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d)
    (hs : s ∈ Icc 0 (2*ε^50)) (t₀ : ℝ) (y : Strip.Point 2) :
    ∃ t ∈ Icc t₀ (t₀+6*ε^50),
      entranceClock t₀ ε (torusProfile z d w) (atLabel s y) = atLabel t y := by
  let ψ := torusProfile z d w
  have hp := mul_le_mul_of_nonneg_left (torusProfile_bound z hw (atLabel s y)) he.le
  have h : |ε*ψ (atLabel s y)| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos he]
    exact hp.trans (by linarith only [small])
  have hb := abs_le.mp h
  rw [entranceClock_ray]
  refine ⟨_,⟨le_add_of_nonneg_right (mul_nonneg hs.1 (by linarith only [hb.1] :
    0 ≤ 1+ε*ψ (atLabel s y))),?_⟩,rfl⟩
  have ub := mul_le_mul_of_nonneg_left (by linarith only [hb.2] :
    1+ε*ψ (atLabel s y) ≤ 3) hs.1
  change t₀+s*(1+ε*ψ (atLabel s y)) ≤ _
  linarith only [hs.2,ub]

theorem SideRay.physical_words (h : SideRay q₀ c y N ε t₀ C)
    (hN : 4 ≤ N) (he : ε ∈ Ioc (0:ℝ) 1) (short : 6*ε^50 ≤ 1/2)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (entry : Smooth q₀ (atLabel t₀ y))
    (initial : ∀ β : Word, 0 < β.length → β.length ≤ 2*N →
      ‖jet β (state q₀) (atLabel t₀ y)‖ ≤ A ∧ ‖jet β q₀.Φ (atLabel t₀ y)‖ ≤ A)
    {t : ℝ} (ht : t ∈ Icc t₀ (t₀+6*ε^50))
    (β : Word) (len : β.length ≤ N) (pos : 0 < β.length) :
    ‖jet β (state c) (atLabel t y)‖ ≤ wordPrice N A C ∧
    ‖jet β c.Φ (atLabel t y)‖ ≤ wordPrice N A C := by
  have h₀ := h.regular t₀ (left_mem_Icc.mpr (ht.1.trans ht.2))
  have field : c.u =ᶠ[𝓝 (c.graph (atLabel t₀ y))] q₀.u := h.physical ▸ EventuallyEq.rfl
  have germ := state_germ_at_meeting h.row h.start h₀ entry field
  have posg := chart_germ_at_meeting (congrArg _ h.row) h₀ entry h.start field
  exact ⟨positive_words hN he short hA hC (fun r hr => (h.regular r hr).packed) germ
      (fun α a b => (initial α a b).1) (fun r hr α a b => (h.rough r hr α a b).1) ht β len pos,
    positive_words hN he short hA hC (fun r hr => (h.regular r hr).graph) posg
      (fun α a b => (initial α a b).2) (fun r hr α a b => (h.rough r hr α a b).2) ht β len pos⟩

/-- The conclusion is evaluated on the chart q actually used by the
energy. Its only post-entry inputs are regularity on this ray, and
the fact that the physical field is the original representative. -/
theorem SideRay.pulled_words (h : SideRay q₀ c y N ε t₀ C)
    (hN : 4 ≤ N) (he : ε ∈ Ioc (0:ℝ) 1) (short : 6*ε^50 ≤ 1/2)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (entry : Smooth q₀ (atLabel t₀ y))
    (initial : ∀ β : Word, 0 < β.length → β.length ≤ 2*N →
      ‖jet β (state q₀) (atLabel t₀ y)‖ ≤ A ∧ ‖jet β q₀.Φ (atLabel t₀ y)‖ ≤ A)
    (z : Angles) (small : ε*d ≤ 1/12) (hw : ‖w‖ ≤ d)
    (hs : s ∈ Icc 0 (2*ε^50)) (row : q.e = q₀.e) (field : q.u = q₀.u)
    (start : q.Φ (atLabel t₀ y) = q₀.Φ (atLabel t₀ y))
    (regular : ∀ u ∈ Icc 0 s,
      Smooth q (entranceClock t₀ ε (torusProfile z d w) (atLabel u y)))
    (α : Word) (pos : 0 < α.length) (len : α.length ≤ N) :
    let F := entranceClock t₀ ε (torusProfile z d w)
    let Y := uniformClockCost N (wordPrice N A C)
    ‖jet α (state q ∘ F) (atLabel s y)‖ ≤ Y ∧
    ‖jet α (q.Φ ∘ F) (atLabel s y)‖ ≤ Y := by
  let F := entranceClock t₀ ε (torusProfile z d w)
  let p := fun u => F (atLabel u y)
  have hF : ContDiff ℝ ∞ F := entranceClock_smooth t₀ ε (torusProfile_smooth z d w)
  have hp : Continuous p := hF.continuous.comp
    ((continuous_id.smul continuous_const).add continuous_const)
  have row' := row.trans h.row.symm
  have field' : q.u = c.u := field.trans h.physical.symm
  have ini : q.Φ (p 0) = c.Φ (p 0) := by
    simp only [p,F,entranceClock_zero]
    exact start.trans h.start.symm
  have side (u : ℝ) (hu : u ∈ Icc 0 s) : Smooth c (p u) := by
    obtain ⟨t,ht,eq⟩ := clock_range z he.1 small hw (Icc_subset_Icc_right hs.2 hu) t₀ y
    have step : p u = atLabel t y := eq
    rw [step]
    exact h.regular t ht
  have g := chart_overlap_germ hs.1 hp (congrArg _ row') ini regular side
    (fun _ _ _ => Filter.Eventually.of_forall fun _ => congrFun field' _)
  have e := right_mem_Icc.mpr hs.1
  have G := state_germ_at_meeting row' g.eq_of_nhds (regular s e) (side s e)
    (Filter.Eventually.of_forall fun _ => congrFun field' _)
  have tend : Tendsto F (𝓝 (atLabel s y)) (𝓝 (p s)) := hF.continuous.continuousAt.tendsto
  have bound (β : Word) (hb : β.length ≤ N) (hpos : 0 < β.length) :
      ‖jet β (state c) (p s)‖ ≤ wordPrice N A C ∧
      ‖jet β c.Φ (p s)‖ ≤ wordPrice N A C := by
    obtain ⟨t,ht,eq⟩ := clock_range z he.1 small hw hs t₀ y
    have hpt : p s = atLabel t y := eq
    rw [hpt]
    exact h.physical_words hN he short hA hC entry initial ht β hb hpos
  have hu : |s| ≤ 1 := by
    rw [abs_of_nonneg hs.1]; linarith only [hs.2,short]
  dsimp only
  rw [(jet_congr (G.comp_tendsto tend) α).eq_of_nhds,
    (jet_congr (g.comp_tendsto tend) α).eq_of_nhds]
  exact ⟨torus_clock_jet_uniform_of_pos_on_slice z he.1.le small hw hu
      (side s e).packed (fun β hb hp => (bound β hb hp).1) α len pos,
    torus_clock_jet_uniform_of_pos_on_slice z he.1.le small hw hu
      (side s e).graph (fun β hb hp => (bound β hb hp).2) α len pos⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.SideRay.pulled_words
