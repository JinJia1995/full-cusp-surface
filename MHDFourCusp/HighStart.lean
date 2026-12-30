import MHDFourCusp.HighIncomingPrefix
import MHDFourCusp.HighRateProgress
import MHDFourCusp.HighCauchy

/-!
# The incoming part of the continuation test

The original development realizes the entire incoming cell. Thus any
time strictly before its right endpoint already has a longer physical
prefix. For a second chart, equality of the position and packed state
as germs suffices to recover the physical field by the local pressure
inverse. Global periodicity is imposed separately.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary
open MHD MHD.Pressure Regional Set Filter Topology
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open PressureRows (forward label db)
open Compression

variable {ε R ρ L δ κ M K H V G I Z J Λ A W X : ℝ} {q n n₀ : ℕ}
  {τ a x : Family → ℝ} {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {B : Box} {g : PressureRows.Chart}

namespace HighCell
variable (c : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X B u w)
include c

theorem automatic_prefixes :
    Icc B.start B.stop ⊆ physicalPrefixes (perturbedProblem ε ξ) B (chart u w ρ) :=
  physical_previous c.automatic_prefix

theorem automatic_progress {t : ℝ} (ht : t < B.stop) :
    ∃ s ∈ physicalPrefixes (perturbedProblem ε ξ) B (chart u w ρ), t < s :=
  ⟨B.stop,c.automatic_prefix,ht⟩

end HighCell

/-- Local agreement on the pressure cell. Periodicity concerns the
whole representative, so we keep it as a separate pair of conditions. -/
structure MatchesCell (B : Box) (f g : PressureRows.Chart) : Prop where
  packed : B.On (fun z => state g =ᶠ[𝓝 z] state f)
  position : B.On (fun z => g.Φ =ᶠ[𝓝 z] f.Φ)
  branch_eq : g.e = f.e
  solution : ∀ j, Function.Periodic g.u (B.shift j)
  coordinate : ∀ j, Function.Periodic g.Φ (B.shift j)

theorem MatchesCell.face {f : PressureRows.Chart} (m : MatchesCell B f g) :
    MatchesFace B f B g :=
  ⟨rfl,rfl,m.packed _ (left_mem_Icc.mpr B.time)⟩

theorem AtPoint.forward_graph {z : Divergence.Point} (h : AtPoint q ρ L κ M u w z)
    (he : 0 < ε) :
    forward (chart u w ρ).u (chart u w ρ).e.ℓ w.origin ((chart u w ρ).graph z) = z := by
  let f := chart u w ρ
  have hp : f.e.ℓ (f.U z) = label z + w.origin := by
    rw [show f.e.ℓ = row (denom i ε) from signed i he]
    exact h.pressure
  change forward f.u f.e.ℓ _ (f.graph z) = z
  rw [forward,f.graph_label]
  change f.graph z + (f.e.ℓ (f.U z) - w.origin - f.Φ z) • db = z
  rw [hp,add_sub_cancel_right,PressureRows.Chart.graph,add_assoc,← add_smul,
    sub_add_sub_cancel,sub_self,zero_smul,add_zero]

theorem AtPoint.transfer {z : Divergence.Point} (h : AtPoint q ρ L κ M u w z)
    (he : 0 < ε) (hs : state g =ᶠ[𝓝 z] state (chart u w ρ))
    (hp : g.Φ =ᶠ[𝓝 z] (chart u w ρ).Φ) (hb : g.e = (chart u w ρ).e) :
    Smooth g z ∧ g.graph z ∈ u.dom ∧ g.u =ᶠ[𝓝 (g.graph z)] u.sol := by
  let f := chart u w ρ
  have hg : g.graph =ᶠ[𝓝 z] f.graph := by
    filter_upwards [hp] with y hy
    rw [PressureRows.Chart.graph,PressureRows.Chart.graph,hy]
  have hU : g.U =ᶠ[𝓝 z] f.U := hs.mono fun _ hx => congrArg Prod.fst hx
  have ht : Tendsto (forward f.u f.e.ℓ w.origin) (𝓝 (f.graph z)) (𝓝 z) := by
    have ht := h.gap.toPatch.forward_smooth.continuousAt.tendsto
    rw [h.forward_graph he] at ht
    exact ht
  have hu : g.u =ᶠ[𝓝 (f.graph z)] f.u := by
    filter_upwards [ht.eventually hg,ht.eventually hU,h.gap.left] with y hy hv hl
    unfold PressureRows.Chart.U at hv
    change f.graph (forward f.u f.e.ℓ w.origin y) = y at hl
    rw [hy,hl] at hv
    exact hv
  have hj : g.J z = f.J z := congrArg (fun a : Q => a.2.1.1) hs.eq_of_nhds
  have ha : g.args z = f.args z :=
    congrArg (fun a : Q => (a.1,a.2.1.2)) hs.eq_of_nhds
  have hv : Smooth f z := h.smooth
  refine ⟨?_,hg.eq_of_nhds.symm ▸ h.inside,?_⟩
  · refine ⟨⟨?_,?_,hv.valid.graph.congr_of_eventuallyEq hp,?_,?_,?_⟩,
      ?_,hv.graph.congr_of_eventuallyEq hp,?_,?_⟩
    · rw [hg.eq_of_nhds]
      exact hv.valid.solution.congr_of_eventuallyEq hu
    · rw [hg.eq_of_nhds]
      exact solves_germ hu hv.valid.physical
    · rw [hj]
      exact hv.valid.positive
    · obtain ⟨a,hc⟩ := hv.valid.coordinate
      refine ⟨a,?_⟩
      filter_upwards [hc,hU] with y hy hv'
      rw [hb,hv']
      exact hy
    · rw [ha,hb]
      exact hv.valid.eigen
    · rw [hg.eq_of_nhds]
      exact hv.physical.congr_of_eventuallyEq hu
    · rw [ha,hb]
      exact hv.speed
    · rw [ha,hb]
      exact hv.vector
  · rw [hg.eq_of_nhds]
    exact hu.trans h.germ

theorem Cell.matched_prefix (c : Cell q ρ L κ M K B u w) (m : MatchesCell B (chart u w ρ) g) :
    B.stop ∈ physicalPrefixes (perturbedProblem ε ξ) B g := by
  have h (s) (hs : s ∈ Icc B.start B.stop) (z) (hz : z ∈ Icc B.lo B.hi) :=
    (c.points s hs z hz).transfer c.clock.scale.pos (m.packed s hs z hz)
      (m.position s hs z hz) m.branch_eq
  exact ⟨B.time,⟨fun s hs z hz => (h s hs z hz).1,c.strip.cutoff,m.solution,m.coordinate⟩,
    fun s hs z => ⟨u,(h s hs z z.property).2⟩⟩

end MHDFourCusp.Terminal.EntranceCell
end
