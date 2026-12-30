import MHDFourCusp.GeneralTerminalTraces
import MHDFourCusp.GeneralJointContact

/-!
# Physical jet estimates on the attained labels

The regular estimates and the expansions are evaluated at the same
event. The inverse label recovered there is the original parameter
of the chart, including both edges of its principal label interval.
-/

set_option autoImplicit false
set_option maxHeartbeats 820000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α)
open PlaneEquations (Point pulled amplitude)
open PlaneEndpoint (J V G)
open Regional (Attained TerminalBounds)
open Interaction (spacing graph)
open scoped ContDiff

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D A s L : ℝ}

theorem terminal_rays (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hd : 0 ≤ D) (hs : ∀ p x, D < |x| → φ p x = 0)
    (ha : D*17 < A) (ht : 4*A < s) (hl : 0 ≤ L) :
    ∃ E > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p T U,
      Patch (b p) (φ p) ε T U → (∀ x, T x ≤ L/ε) →
      ∀ i (q : Point), Attained T U i q.1 q.2 → s ≤ q.1 → |q.2| ≤ A →
        let d := timingData (hb p) (hm p) i
        let Y := X U i
        0 < spacing Y q ∧ Mixed.Bounds i U Y q 6 3 C ε ∧
        d.Spacing E ε q.1 q.2 (spacing Y q) ∧
        d.First E ε q.1 q.2 (deriv (J Y q.1) q.2) ∧
        d.Second E ε q.1 q.2 (deriv (deriv (J Y q.1)) q.2) ∧
        d.TimeRate E ε q.2 (fderiv ℝ (spacing Y) q (1,0)) ∧
        d.Position E ε q.1 q.2 (Y q) ∧
        d.Wave (genuine i (background (b p))) E ε q.2 (amplitude i U Y q) := by
  obtain ⟨C,hC,mixed⟩ := regular_estimates hb hc (fun p => (hm p).profile)
    hf hd hs 6 (n := 3) (by decide) (by norm_num; exact ha) ht hl
  obtain ⟨E,hE,profile⟩ := profile_estimates hb hc hm hf hd hs ha ht hl
  refine ⟨E,hE,C,hC,?_⟩
  filter_upwards [mixed,profile] with ε mix acc
  rintro p T U ⟨hT,hpos,h₀,sol,smooth⟩ top i q hq late small
  let z := graph (X U i) q
  have hbelow : PlaneFlow.Below T z := hq.below
  have htime : z.1 ≤ L/ε := hbelow.2.le.trans (top _)
  have inv : α U i z = q.2 := hq.inverse
  have principal : |α U i z| ≤ A := by rw [inv]; exact small
  have eq : Bootstrap.q (α U) i z = q := Prod.ext rfl inv
  have r := mix p T U hT hpos h₀ sol smooth z hbelow htime
  have j := r.2.1 i
  have m := ((r.2.2.2 late).2 i principal).2
  have e := acc p T U hT hpos h₀ sol smooth z hbelow late htime i principal
  unfold Bootstrap.J at j
  rw [eq] at j m
  dsimp only at e
  rw [inv] at e
  exact ⟨j,m,e⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.terminal_rays
