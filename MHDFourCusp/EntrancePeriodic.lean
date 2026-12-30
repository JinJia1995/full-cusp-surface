import MHDFourCusp.EntrancePeaks

/-!
# Periodicity of the pressure coordinates

A translated old label gives a competing point in the same interval.
Uniqueness identifies the translated inverse even though the inverse
outside the working strip is left unspecified.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}


def turn (j : Fin 2) (y : Y 2) := y + (2*Real.pi) • (Pi.single j 1 : Y 2)

theorem turn_event (j : Fin 2) (s b : ℝ) (y : Y 2) :
    event s b (turn j y) = Cauchy.shift j (event s b y) := by
  rw [turn,event,liftY_step,← add_assoc]
  rfl

namespace EntranceStrip
variable (g : EntranceStrip N q ρ u d w t)
include g

theorem turn_label (hs : s ∈ Times ε τ i) (hl : |l| ≤ ρ/2) (y : Y 2) (j : Fin 2) :
    oldLabel u w ρ s l (turn j y) = oldLabel u w ρ s l y := by
  have hv := g.old hs hl y
  have hw := g.old hs hl (turn j y)
  have hd := (g.points _ hs _ hv.1.le y).inside
  apply (g.levels hs (turn j y)).strict.injOn (abs_le.mp hw.1.le) (abs_le.mp hv.1.le)
  refine hw.2.1.trans ?_
  conv_lhs => rw [← hv.2.1]
  rw [pressureLevel,pressureLevel,Window.base,Window.base,turn_event]
  have hh : u.sol (Cauchy.shift j (w.base (s,oldLabel u w ρ s l y) y)) =
      u.sol (w.base (s,oldLabel u w ρ s l y) y) := u.shift j _ hd
  rw [Window.base] at hh
  rw [hh]

theorem periodic (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) (j : Fin 2) :
    let f := actualChart u w ρ t
    f.Φ (event s l (turn j y)) = f.Φ (event s l y) ∧
    f.U (event s l (turn j y)) = f.U (event s l y) ∧
    f.J (event s l (turn j y)) = f.J (event s l y) := by
  intro f
  have he (a : ℝ) (ha : |a| < ρ/2) :
      locationLine f s (turn j y) a = locationLine f s y a := by
    change actualPosition u w ρ _ = actualPosition u w ρ _
    rw [actual_event,actual_event,g.turn_label (interior_subset hs) ha.le]
  have hh : locationLine f s (turn j y) =ᶠ[𝓝 l] locationLine f s y :=
    (continuousAt_id.abs.eventually_lt continuousAt_const hl).mono fun a ha => he _ ha
  have hd (v : Y 2) : HasDerivAt (locationLine f s v) (f.J (event s l v)) l :=
    ((g.at_level hs hl v).2.2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt l
      (event_label s l v)
  refine ⟨he l hl,?_,(hd _).deriv.symm.trans (hh.deriv_eq.trans (hd _).deriv)⟩
  have h₀ : f.graph (event s l (turn j y)) = Cauchy.shift j (f.graph (event s l y)) := by
    rw [event_graph,event_graph,he l hl,turn_event]
  unfold PressureRows.Chart.U
  rw [h₀]
  exact u.shift j _ (g.graph_mem hs hl y).1

theorem peak_periodic (hs : s ∈ interior (Times ε τ i)) (y : Y 2) (j : Fin 2) :
    Peak (actualChart u w ρ t) ρ s (turn j y) l ↔ Peak (actualChart u w ρ t) ρ s y l := by
  have he (a : ℝ) (ha : a ∈ Tube.Labels (ρ/4)) :
      spacingLine (actualChart u w ρ t) s (turn j y) a =
        spacingLine (actualChart u w ρ t) s y a := (g.periodic hs (inner_label g.size.1 ha) y j).2.2
  constructor
  · exact fun h => ⟨h.1,fun a ha => (he l h.1).symm.trans_le ((h.2 a ha).trans_eq (he a ha))⟩
  · exact fun h => ⟨h.1,fun a ha => (he l h.1).trans_le ((h.2 a ha).trans_eq (he a ha).symm)⟩

end EntranceStrip
end MHDFourCusp.Terminal
end
