import PrefixLimit

namespace Cusp.TerminalUpgrade

open Set Filter
open scoped Topology

variable {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Values converge also at varying points in a common regular prefix. This
extracts the moving-value half from the same local uniform convergence
which the original finite-order proof uses for moving first derivatives. -/
theorem moving_values_of_localJets {W : ℕ → D → E}
    {x : D} (h : Cusp.StripNorm.LocalJets W x) {p : ℕ → D}
    (hp : Tendsto p atTop (𝓝 x)) :
    Tendsto (fun i => W i (p i)) atTop (𝓝 (Cusp.StripNorm.limitField W x)) := by
  obtain ⟨s,ho,hx,sm,V,J,hV,_⟩ := h
  have c : ContinuousOn V s := hV.continuousOn (sm.mono fun _ hi y hy =>
    (hi y hy).continuousAt.continuousWithinAt)
  have hps : Tendsto p atTop (𝓝[s] x) := by rwa [ho.nhdsWithin_eq hx]
  have move := hV.tendsto_comp (c x hx) hps
  simpa only [Cusp.StripNorm.limitField,(hV.tendsto_at hx).limUnder_eq] using move

/-- A graph-state identity from the approximating smooth solutions passes
to the common finite-order solution on each regular prefix. -/
theorem graph_state_of_localJets {W : ℕ → D → E}
    {x : D} (h : Cusp.StripNorm.LocalJets W x) {p : ℕ → D}
    (hp : Tendsto p atTop (𝓝 x)) {Q : ℕ → E} {q : E}
    (hQ : Tendsto Q atTop (𝓝 q)) (hmatch : ∀ᶠ i in atTop, Q i = W i (p i)) :
    q = Cusp.StripNorm.limitField W x :=
  tendsto_nhds_unique_of_eventuallyEq hQ (moving_values_of_localJets h hp) hmatch

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.moving_values_of_localJets
#print axioms Cusp.TerminalUpgrade.graph_state_of_localJets
