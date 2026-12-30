import MHDFourCusp.TiltedChartMeasured
import MHDFourCusp.TiltedChartEntryRate

/-!
# Separating the large incoming cell from the shrinking trial cell

All the entrance comparisons use the parent cell. The pencil only
asks for open trials on some common subcell. Its width and the trial
representatives may depend on the perturbed solution. Even the choice
of representatives for the different slopes need not be given jointly.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope)
open PressureRows (Chart Axis dy)

variable {P : Problem 2 State}

def OpenPencil (u : Development P) (q : Chart) (t₀ : ℝ) (i : Family) (ε d : ℝ)
    (flat tilted : Budget) (l h : Strip.Point 2) : Prop :=
  ∃ (a b : Strip.Point 2) (r : ℝ), 0 < r ∧ Icc a b ⊆ Icc l h ∧ a 0 = -r ∧ b 0 = r ∧
    (∀ j : Fin 2, a j.succ = 0) ∧ (∀ j : Fin 2, b j.succ = 2*Real.pi) ∧
    Nonempty (Trial u q t₀ i ε (fun _ : Icc a b => 1) flat) ∧
    ∀ (z : Angles) (p : Slope), ‖p‖ ≤ ε*d →
      Nonempty (Trial u q t₀ i ε (fun y : Icc a b => History.speed (ε*d) p (offset z y)) tilted)

theorem OpenPencil.tested {u : Development P} {q : Chart} {t₀ ε d : ℝ} {i : Family}
    {w : Setup} {v : Budget} {l h : Strip.Point 2}
    (trials : OpenPencil u q t₀ i ε d w.base v l h)
    (started : 0 < t₀) (periods : ∀ j : Axis, P.period j = 2*Real.pi)
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (source : Source u q t₀ ε w.c w.k w.K l h) :
    Nonempty (Tested u q t₀ i ε d w v) := by
  obtain ⟨a,b,r,hr,sub,left,right,lo,up,⟨flat⟩,clocks⟩ := trials
  exact ⟨⟨a,b,r,hr,left,right,lo,up,source.restrict sub,flat,started,periods,
    faceValues_of_periodic t₀ per,fun z p hp => Classical.choice (clocks z p hp)⟩⟩

/-- The same smallness threshold works for all parent cells satisfying the
stated entrance conditions. The conclusion is conditional on the open
trials, not on the existence of any endpoint or terminal chart. -/
theorem graphs_of_pencils (w : Family → Setup) (A : Family → ℝ) :
    ∃ d₀ > (0:ℝ), ∀ d ≥ d₀, ∀ tilted : Family → Budget,
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} (u : Development P)
      (q : Family → Chart) (t₀ : Family → ℝ) (l h : Family → Strip.Point 2),
      (∀ j : Axis, P.period j = 2*Real.pi) →
      (∀ i : Family, |t₀ i-i.τ/ε| ≤ A i) → (∀ i, 0 < t₀ i) →
      (∀ i, ∀ j : Axis, Function.Periodic (q i).Φ ((2*Real.pi) • dy j)) →
      (∀ i, Source u (q i) (t₀ i) ε (w i).c (w i).k (w i).K (l i) (h i)) →
      (∀ i, OpenPencil u (q i) (t₀ i) i ε d (w i).base (tilted i) (l i) (h i)) →
      ∃ T X, FourGraphs u q t₀ ε d T X := by
  obtain ⟨d₀,pos,all⟩ := four_graphs w A
  refine ⟨d₀,pos,fun d hd tilted => ?_⟩
  filter_upwards [all d hd tilted] with ε applyFour
  intro P u q t₀ l h periods near start per source trials
  exact applyFour u q t₀ near fun i =>
    Classical.choice ((trials i).tested (start i) periods (per i) (source i))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.graphs_of_pencils
