import MHDFourCusp.HighDrift
import MHDFourCusp.HighRestriction

/-!
# A qualitative continuation test

Fix a chart and consider all the times reached by closed regular
prefixes. No step length is specified. If the minimum stays above j
up to a time t, it suffices to have some regular prefix ending after t.

For fixed j, take the supremum of the times when the minimum is at
least j. Monotonicity gives the same lower bound at all earlier times.
The extra length of one continuation beyond this supremum supplies
a common step for all the times in question.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary
open MHD MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top (μ level)

section RealClock
variable {a b T : ℝ} {S : Set ℝ} {m : ℝ → ℝ}

/-- A common step is a consequence of the qualitative continuation
property and a decreasing clock. Continuity of the clock at the
supremum is not required. -/
theorem restart_of_continuation (hab : a ≤ b) (hb : b < T) (hp : 0 < m a)
    (hS : S ⊆ Icc a b) (prev : ∀ u ∈ S, Icc a u ⊆ S)
    (fall : ∀ u ∈ S, ∀ s ∈ Icc a u, m u ≤ m s)
    (extend : ∀ t ∈ Icc a b, ∀ j > (0:ℝ),
      (∀ s ∈ Ico a t, s ∈ S ∧ j ≤ m s) → ∃ u ∈ S, t < u) :
    TerminalTrace.Restart S m a T := by
  obtain ⟨u,hu,hu'⟩ := extend a (left_mem_Icc.mpr hab) 1 zero_lt_one (by simp)
  have h₀ := prev u hu (left_mem_Icc.mpr hu'.le)
  refine ⟨hab.trans_lt hb,h₀,hp,hS.trans (Icc_subset_Icc_right hb.le),prev,?_⟩
  intro j hj
  let A := {s | s ∈ S ∧ j ≤ m s}
  by_cases hn : A.Nonempty
  · have hs : ∀ s ∈ A, s ≤ b := fun _ h => (hS h.1).2
    have hd : BddAbove A := ⟨b,hs⟩
    have ha : a ≤ sSup A := by
      obtain ⟨s,hs⟩ := hn
      exact (hS hs.1).1.trans (le_csSup hd hs)
    have hh : ∀ s ∈ Ico a (sSup A), s ∈ S ∧ j ≤ m s := by
      intro s h
      obtain ⟨w,hw,hw'⟩ := exists_lt_of_lt_csSup hn h.2
      have hsw : s ∈ Icc a w := ⟨h.1,hw'.le⟩
      exact ⟨prev w hw.1 hsw,hw.2.trans (fall w hw.1 s hsw)⟩
    obtain ⟨v,hv,hv'⟩ := extend (sSup A) ⟨ha,csSup_le hn hs⟩ j hj hh
    refine ⟨v-sSup A,sub_pos.mpr hv',?_⟩
    intro s hs hj'
    have h₁ := le_csSup hd (show s ∈ A from ⟨hs,hj'⟩)
    have h₂ : s+(v-sSup A) ≤ v := by linarith only [h₁]
    exact prev v hv ⟨le_min (hab.trans hb.le)
      ((hS hs).1.trans (le_add_of_nonneg_right (sub_nonneg.mpr hv'.le))),
      (min_le_right _ _).trans h₂⟩
  · exact ⟨1,zero_lt_one,fun s hs hj' => (hn ⟨s,hs,hj'⟩).elim⟩

end RealClock

variable {ε Y : ℝ} {i : Family} {B : Box} {g : PressureRows.Chart}
  {P₁ : FullBoundary.Problem 2 State} {s t : ℝ}

/-- These times belong to a single chart. The realization condition
connects its physical field to the given Cauchy problem. -/
def regularPrefixes (P₁ : FullBoundary.Problem 2 State) (B : Box) (g : PressureRows.Chart)
    (i : Family) (ε Y : ℝ) : Set ℝ :=
  {t | ∃ ht : B.start ≤ t,
    TerminalTrace.Controlled (TerminalTrace.through B t ht) g (fraction i*ε) (Y/ε) ∧
    ∀ s ∈ Icc B.start t, ∀ z : Top.Cell B, ∃ d : Development P₁,
      g.graph (event s z) ∈ d.dom ∧ g.u =ᶠ[𝓝 (g.graph (event s z))] d.sol}

theorem regular_previous (ht : t ∈ regularPrefixes P₁ B g i ε Y) :
    Icc B.start t ⊆ regularPrefixes P₁ B g i ε Y := by
  obtain ⟨ht,hc,hr⟩ := ht
  intro s hs
  have hs' : s ∈ Icc (TerminalTrace.through B t ht).start (TerminalTrace.through B t ht).stop :=
    hs
  exact ⟨hs.1,Restriction.controlled hc hs',fun r h => hr r ⟨h.1,h.2.trans hs.2⟩⟩

theorem regular_clock (ht : t ∈ regularPrefixes P₁ B g i ε Y) :
    0 < μ B g t ∧ ∀ s ∈ Icc B.start t,
      μ B g t + fraction i*ε * (t-s) ≤ μ B g s := by
  obtain ⟨ht,⟨_,_,_,_,_,_,_,_,_,tube,_⟩,_⟩ := ht
  let b := TerminalTrace.through B t ht
  have h₁ : t ∈ Icc b.start b.stop := right_mem_Icc.mpr ht
  constructor
  · obtain ⟨z,hz⟩ := (tube.toStrip.minimum h₁).1
    change 0 < μ b g t
    rw [← hz]
    exact (tube.smooth t h₁ z z.property).valid.positive
  · intro s hs
    have h₂ : s ∈ Icc b.start b.stop := hs
    obtain ⟨z,hz⟩ := (tube.toStrip.minimum h₂).1
    have hm := (tube.toStrip.minimum h₁).2 (show level b g t z ∈ range (level b g t)
      from ⟨z,rfl⟩)
    exact (add_le_add_right hm _).trans ((TerminalTrace.squeeze tube h₁ hs z).1.trans_eq hz)

theorem regular_duration (he : 0 < ε) (h₀ : μ B g B.start ≤ (51/50)*i.k*ε^51)
    (ht : t ∈ regularPrefixes P₁ B g i ε Y) :
    t ∈ Icc B.start (B.start + (51/49)*ε^50) := by
  have hs : B.start ≤ t := ht.choose
  obtain ⟨h₁,h₂⟩ := regular_clock ht
  refine ⟨hs,sub_le_iff_le_add'.mp ?_⟩
  apply le_of_mul_le_mul_left _ (mul_pos (fraction_pos i) he)
  exact ((le_add_of_nonneg_left h₁.le).trans (h₂ _ (left_mem_Icc.mpr hs))).trans
    (h₀.trans_eq (by unfold fraction; ring))

/-- A continuation may have an arbitrarily small extra length.
The test at the initial time asks only for one nontrivial prefix. -/
def Continues (P₁ : FullBoundary.Problem 2 State) (B : Box) (g : PressureRows.Chart)
    (i : Family) (ε Y : ℝ) :=
  ∀ t ∈ Icc B.start (B.start + (51/49)*ε^50), ∀ j > (0:ℝ),
    (∀ s ∈ Ico B.start t, s ∈ regularPrefixes P₁ B g i ε Y ∧ j ≤ μ B g s) →
    ∃ u ∈ regularPrefixes P₁ B g i ε Y, t < u

theorem Continues.restart (h : Continues P₁ B g i ε Y) (he : 0 < ε)
    (hp : 0 < μ B g B.start) (h₀ : μ B g B.start ≤ (51/50)*i.k*ε^51) :
    TerminalTrace.Restart (regularPrefixes P₁ B g i ε Y) (μ B g)
      B.start (B.start + 2*ε^50) := by
  refine restart_of_continuation (b := B.start + (51/49)*ε^50)
    (le_add_of_nonneg_right (by positivity)) ?_ hp
    (fun _ ht => regular_duration he h₀ ht) (fun _ ht => regular_previous ht) ?_ h
  · linarith only [pow_pos he 50]
  · intro u hu s hs
    exact (le_add_of_nonneg_right
      (mul_nonneg (mul_pos (fraction_pos i) he).le (sub_nonneg.mpr hs.2))).trans
      ((regular_clock hu).2 s hs)

end MHDFourCusp.Terminal.EntranceCell
end
