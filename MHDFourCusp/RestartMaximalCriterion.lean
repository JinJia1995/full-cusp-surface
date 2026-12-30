import MHDFourCusp.RestartMaximalPrefix
import MHDFourCusp.HighTrialCauchyFour

/-! To construct a chart with the final continuation property it
suffices to reach a later time with some matching chart whenever
the limiting spacing is positive. No extension property is required
of an arbitrary preassigned global representative. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.CartesianEnergy (perturbedProblem)
open PressureEnergy (Box)
open scoped Topology

def CanReachLater {ε : ℝ} {ξ : PressureEnergy.Space → State}
    (u : Development (perturbedProblem ε ξ)) (B : Box) (f : PressureRows.Chart) : Prop :=
  ∀ g : PressureRows.Chart, g.u = physical u → MatchingEntrance B f g →
    ∀ t ∈ Ioc B.start (B.start+(51/49)*ε^50), ∀ j > (0:ℝ),
      (∀ s ∈ Ico B.start t, s ∈ physicalPrefixes (perturbedProblem ε ξ) B g ∧ j ≤ Top.μ B g s) →
      ∃ s ∈ reachedTimes u B f, t < s

theorem positive_spacing_continuation_of_reach {i : Family} {ε : ℝ}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)} (hU : Greatest u)
    {B : Box} {f : PressureRows.Chart} (hB : 0 < B.start) (heq : f.e = branch i ε)
    (h₀ : ∃ s ∈ reachedTimes u B f, B.start < s)
    (hBound : BddAbove (reachedTimes u B f)) (hExtend : CanReachLater u B f) :
    ∃ g : PressureRows.Chart, PositiveSpacingContinuation (perturbedProblem ε ξ) B f g i ε := by
  obtain ⟨s₀,hs₀,h₀⟩ := h₀
  have hNonempty : (reachedTimes u B f).Nonempty := ⟨s₀,hs₀⟩
  let T := sSup (reachedTimes u B f)
  have hGap : B.start < T := lt_csSup_of_lt hBound hs₀ h₀
  obtain ⟨g,hField,hMatch,hPer,hΦ,hPast⟩ :=
    chart_on_all_shorter_prefixes hU hB hNonempty hBound hGap
  refine ⟨g,hMatch.face,hMatch.position,hMatch.branch.trans heq,hPer,hΦ,?_⟩
  intro t ht j hj hHist
  rcases lt_trichotomy t T with htT|rfl|hTt
  · let s := (t+T)/2
    have hts : t < s := by dsimp [s]; linarith only [htT]
    have hsT : s < T := by dsimp [s]; linarith only [htT]
    exact ⟨s,hPast s ⟨(ht.1.trans hts).le,hsT⟩,hts⟩
  · obtain ⟨s,hs,hTs⟩ := hExtend g hField hMatch T ht j hj hHist
    exact False.elim ((not_lt_of_ge (le_csSup hBound hs)) hTs)
  · let s := (T+t)/2
    have hsT : T < s := by dsimp [s]; linarith only [hTt]
    have hst : s < t := by dsimp [s]; linarith only [hTt]
    have hs : s ∈ reachedTimes u B f :=
      ⟨⟨g,hField,hMatch,(hHist s ⟨(hGap.trans hsT).le,hst⟩).1⟩⟩
    exact False.elim ((not_lt_of_ge (le_csSup hBound hs)) hsT)

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.positive_spacing_continuation_of_reach
