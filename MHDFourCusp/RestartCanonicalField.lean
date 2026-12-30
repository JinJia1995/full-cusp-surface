import MHDFourCusp.PrefixRestartRange
import MHDFourCusp.PressureChartGermTransfer

/-! Keep the physical field fixed when comparing or pasting pressure
charts. It is the periodic representative of the greatest Cauchy
development, with the rest state outside its domain. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.CartesianEnergy (perturbedProblem)
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped ContDiff Topology

theorem physical_prefix_from_germs {P : FullBoundary.Problem 2 State} {B : Box}
    {g g' : PressureRows.Chart} {b : ℝ}
    (h : b ∈ physicalPrefixes P B g)
    (hg : ∀ s ∈ Icc B.start b, ∀ z ∈ Icc B.lo B.hi, SameChartGerm g g' (event s z))
    (hu : ∀ j, Function.Periodic g'.u (B.shift j))
    (hΦ : ∀ j, Function.Periodic g'.Φ (B.shift j)) :
    b ∈ physicalPrefixes P B g' := by
  obtain ⟨hb,hStrip,hRep⟩ := h
  refine ⟨hb,⟨fun s hs z hz => (hg s hs z hz).smooth (hStrip.smooth s hs z hz),
    hStrip.cutoff,hu,hΦ⟩,?_⟩
  intro s hs z
  obtain ⟨d,hin,he⟩ := hRep s hs z
  have h' := hg s hs z z.property
  rw [h'.graph.eq_of_nhds]
  exact ⟨d,hin,h'.field.trans he⟩

def canonicalChart {ε : ℝ} {ξ : PressureEnergy.Space → State}
    (u : Development (perturbedProblem ε ξ)) (g : PressureRows.Chart) : PressureRows.Chart :=
  ⟨physical u,g.Φ,g.e⟩

theorem canonicalChart_germ {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} (hU : Greatest u)
    {B : Box} {g : PressureRows.Chart} {b : ℝ} (h : b ∈ physicalPrefixes (perturbedProblem ε ξ) B g)
    (ha : 0 < B.start) {s : ℝ} (hs : s ∈ Icc B.start b) {z : PressureEnergy.Space}
    (hz : z ∈ Icc B.lo B.hi) :
    SameChartGerm g (canonicalChart u g) (event s z) := by
  obtain ⟨hin,he,_⟩ :=
    physical_prefix_representation h hU (ha.trans_le hs.1) hs hz
  have htime : 0 < Cartesian.time 2 (g.graph (event s z)) := by
    rw [PressureRows.Chart.graph,map_add,map_smul,show Cartesian.time 2 PressureRows.db = 0 from by
      simp [PressureRows.db,Divergence.dx,Cartesian.time,Cartesian.e],smul_zero,add_zero,
      ClockVariation.space_event,FullAtlas.time_event]
    exact ha.trans_le hs.1
  exact ⟨rfl,EventuallyEq.rfl,(physical_germ u hin htime).trans he.symm⟩

theorem canonicalChart_prefix {i : Family} {ε : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} (hU : Greatest u)
    {τ δ b : ℝ} {hd : 0 < δ} {g : PressureRows.Chart}
    (h : b ∈ physicalPrefixes (perturbedProblem ε ξ) (box ε τ hd) g)
    (ha : 0 < (box ε τ hd).start) :
    b ∈ physicalPrefixes (perturbedProblem ε ξ) (box ε τ hd) (canonicalChart u g) := by
  obtain ⟨ht,strip,hrep⟩ := h
  have hT : b ∈ physicalPrefixes (perturbedProblem ε ξ) (box ε τ hd) g := ⟨ht,strip,hrep⟩
  refine physical_prefix_from_germs hT (fun _ hs _ hz => canonicalChart_germ hU hT ha hs hz) ?_ strip.coordinate
  intro j p
  change physical u (p+(box ε τ hd).shift j) = physical u p
  rw [box_shift]
  exact physical_periodic u j p

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.canonicalChart_prefix
