import MHDFourCusp.HighRateProgress
import MHDFourCusp.ClockVariationTube

/-! A physical pressure prefix covers an ordinary spatial interval
on each transverse line. This identifies the interior part of the
Cauchy slice for a restart and does not assume an exterior buffer. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary MHD MHD.PressureWord Set Filter Topology
open PressureRows (Chart label)
open PressureEnergy (Box)
open TerminalTrace (through)
open scoped Topology

private theorem graph_event (g : PressureRows.Chart) (t l : ℝ) (y : FullAtlas.Y 2) :
    g.graph (FullAtlas.event t l y) =
      FullAtlas.event t (g.Φ (FullAtlas.event t l y)) y := by
  let x := g.Φ (FullAtlas.event t l y)
  unfold Chart.graph
  rw [show label (FullAtlas.event t l y) = l from FullAtlas.long_event _ _ _]
  change FullAtlas.event t l y + (x-l) • Cartesian.e (some 0) = FullAtlas.event t x y
  rw [sub_smul]
  unfold FullAtlas.event
  abel

theorem pressure_section_covers {b : Box} {g : PressureRows.Chart} {v : ℝ → ℝ}
    (h : Strip b g v) {t : ℝ} (ht : t ∈ Icc b.start b.stop)
    {y : FullAtlas.Y 2} (hy : ∀ j, y j ∈ Icc (b.lo j.succ) (b.hi j.succ))
    {x : ℝ} (hx : x ∈ Icc (g.Φ (FullAtlas.event t (b.lo 0) y))
      (g.Φ (FullAtlas.event t (b.hi 0) y))) :
    ∃ z ∈ Icc b.lo b.hi,
      g.graph (PressureEnergy.event t z) = FullAtlas.event t x y := by
  let Z := fun l : ℝ => (Fin.cases l y : PressureEnergy.Space)
  let f := fun l : ℝ => g.Φ (FullAtlas.event t l y)
  have hZ (l : ℝ) (hl : l ∈ Icc (b.lo 0) (b.hi 0)) : Z l ∈ Icc b.lo b.hi :=
    ⟨fun j => Fin.cases hl.1 (fun k => (hy k).1) j,
     fun j => Fin.cases hl.2 (fun k => (hy k).2) j⟩
  have hz (l : ℝ) : PressureEnergy.event t (Z l) = FullAtlas.event t l y := by
    rw [ClockVariation.space_event]
    rfl
  have hf : ContinuousOn f (Icc (b.lo 0) (b.hi 0)) := by
    intro l hl
    have hh := (h.smooth t ht (Z l) (hZ l hl)).graph.continuousAt
    rw [hz] at hh
    have hPath : Continuous (fun l : ℝ => FullAtlas.event t l y) :=
      FullAtlas.continuous_event continuous_const continuous_id continuous_const
    have hp : Tendsto (fun k : ℝ => FullAtlas.event t k y) (𝓝 l) (𝓝 (FullAtlas.event t l y)) :=
      hPath.continuousAt
    have hc : ContinuousAt (g.Φ ∘ (fun l : ℝ => FullAtlas.event t l y)) l := hh.tendsto.comp hp
    exact hc.continuousWithinAt
  obtain ⟨l,hl,hl'⟩ := intermediate_value_Icc (b.sides 0) hf hx
  refine ⟨Z l,hZ l hl,?_⟩
  rw [hz,graph_event,show g.Φ (FullAtlas.event t l y) = x from hl']

theorem physical_prefix_covers_section {P : FullBoundary.Problem 2 State}
    {B : Box} {g : PressureRows.Chart} {T : ℝ} (hT : T ∈ physicalPrefixes P B g)
    {u : Development P} (hU : Greatest u) {t : ℝ} (ht₀ : 0 < t)
    (ht : t ∈ Icc B.start T)
    {y : FullAtlas.Y 2} (hy : ∀ j, y j ∈ Icc (B.lo j.succ) (B.hi j.succ))
    {x : ℝ} (hx : x ∈ Icc (g.Φ (FullAtlas.event t (B.lo 0) y))
      (g.Φ (FullAtlas.event t (B.hi 0) y))) :
    let p := FullAtlas.event t x y
    p ∈ u.dom ∧ g.u =ᶠ[𝓝 p] u.sol := by
  obtain ⟨ht₁,hStrip,hrepr⟩ := hT
  obtain ⟨z,hz,hgraph⟩ :=
    pressure_section_covers hStrip ht hy hx
  obtain ⟨d,hd,hsol⟩ := hrepr t ht ⟨z,hz⟩
  rw [hgraph] at hd hsol
  refine ⟨(hU d).1 hd,hsol.trans ?_⟩
  have hp : 0 < Cartesian.time 2 (FullAtlas.event t x y) := by
    simpa only [FullAtlas.time_event] using ht₀
  filter_upwards [d.nhds_of_pos hd hp] with w hw
  exact ((hU d).2 hw).symm

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.physical_prefix_covers_section
