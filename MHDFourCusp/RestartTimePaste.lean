import MHDFourCusp.RestartCanonicalField
import MHDFourCusp.PrefixRestartOverlap

/-! Paste two pressure charts at a time where their physical prefixes
overlap. Before the cut this construction is identical as a global
function, not merely equal at labels in the periodic box. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.CartesianEnergy (perturbedProblem)
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped Topology

def timePaste (a : ℝ) (g g' : PressureRows.Chart) : PressureRows.Chart :=
  ⟨g.u,(fun z => if Cartesian.time 2 z ≤ a then g.Φ z else g'.Φ z),g.e⟩

theorem timePaste_left {a : ℝ} (g g' : PressureRows.Chart) {z : Point}
    (hz : Cartesian.time 2 z ≤ a) : (timePaste a g g').Φ z = g.Φ z := if_pos hz

theorem timePaste_left_germ {a : ℝ} (g g' : PressureRows.Chart) {z : Point}
    (hz : Cartesian.time 2 z < a) : (timePaste a g g').Φ =ᶠ[𝓝 z] g.Φ := by
  filter_upwards [(isOpen_lt (Cartesian.time 2).continuous continuous_const).mem_nhds hz] with w hw
  exact timePaste_left g g' hw.le

theorem timePaste_right_germ {a : ℝ} (g g' : PressureRows.Chart) {z : Point}
    (hz : a < Cartesian.time 2 z) : (timePaste a g g').Φ =ᶠ[𝓝 z] g'.Φ := by
  filter_upwards [(isOpen_lt continuous_const (Cartesian.time 2).continuous).mem_nhds hz] with w hw
  exact if_neg (not_le.mpr hw)

theorem timePaste_seam_germ {a : ℝ} {g g' : PressureRows.Chart} {z : Point}
    (h : g.Φ =ᶠ[𝓝 z] g'.Φ) : (timePaste a g g').Φ =ᶠ[𝓝 z] g'.Φ := by
  filter_upwards [h] with w hw
  simp only [timePaste,hw,ite_self]

theorem physical_prefix_timePaste {P : FullBoundary.Problem 2 State}
    {u : Development P} (hU : Greatest u) {B : Box} {g g' : PressureRows.Chart}
    {a T T' : ℝ} (hT : T ∈ physicalPrefixes P B g) (hT' : T' ∈ physicalPrefixes P B g')
    (hB : 0 < B.start) (ha : B.start ≤ a) (hL : a ≤ T) (hR : a ≤ T')
    (hu : g.u = g'.u) (he : g.e = g'.e)
    (hf : ∀ z ∈ Icc B.lo B.hi, g.Φ (event B.start z) = g'.Φ (event B.start z)) :
    T' ∈ physicalPrefixes P B (timePaste a g g') := by
  obtain ⟨ht,h,hp⟩ := hT
  obtain ⟨ht',h',hp'⟩ := hT'
  let k := timePaste a g g'
  have hTime (s : ℝ) (z : PressureEnergy.Space) : Cartesian.time 2 (event s z) = s := by
    rw [ClockVariation.space_event,FullAtlas.time_event]
  have hSeam (z : PressureEnergy.Space) (hz : z ∈ Icc B.lo B.hi) :
      k.Φ =ᶠ[𝓝 (event a z)] g'.Φ :=
    timePaste_seam_germ (physical_prefix_graph_overlap hU ⟨ht,h,hp⟩ ⟨ht',h',hp'⟩ hB he hf a ⟨ha,le_min hL hR⟩ z hz)
  have hG (s : ℝ) (hs : s ∈ Icc B.start T') (z : PressureEnergy.Space)
      (hz : z ∈ Icc B.lo B.hi) :
      Smooth k (event s z) ∧ ∃ d : Development P, k.graph (event s z) ∈ d.dom ∧
        k.u =ᶠ[𝓝 (k.graph (event s z))] d.sol := by
    rcases lt_trichotomy s a with hs'|rfl|hs'
    · have hst : s ∈ Icc B.start T := ⟨hs.1,hs'.le.trans hL⟩
      have hg : SameChartGerm g k (event s z) :=
        ⟨rfl,timePaste_left_germ _ _ (by rwa [hTime]),EventuallyEq.rfl⟩
      obtain ⟨d,hin,hd⟩ := hp s hst ⟨z,hz⟩
      refine ⟨hg.smooth (h.smooth s hst z hz),d,?_⟩
      rw [hg.graph.eq_of_nhds]
      exact ⟨hin,hd⟩
    · have hg : SameChartGerm g' k (event s z) :=
        ⟨he,hSeam z hz,show g.u =ᶠ[𝓝 (g'.graph (event s z))] g'.u from hu.eventuallyEq⟩
      obtain ⟨d,hin,hd⟩ := hp' s hs ⟨z,hz⟩
      refine ⟨hg.smooth (h'.smooth s hs z hz),d,?_⟩
      rw [hg.graph.eq_of_nhds]
      exact ⟨hin,hg.field.trans hd⟩
    · have hg : SameChartGerm g' k (event s z) :=
        ⟨he,timePaste_right_germ _ _ (by rwa [hTime]),
          show g.u =ᶠ[𝓝 (g'.graph (event s z))] g'.u from hu.eventuallyEq⟩
      obtain ⟨d,hin,hd⟩ := hp' s hs ⟨z,hz⟩
      refine ⟨hg.smooth (h'.smooth s hs z hz),d,?_⟩
      rw [hg.graph.eq_of_nhds]
      exact ⟨hin,hg.field.trans hd⟩
  have hPer (j : Fin 2) : Function.Periodic k.Φ (B.shift j) := by
    intro p
    change (if Cartesian.time 2 (p+B.shift j) ≤ a then g.Φ (p+B.shift j) else g'.Φ (p+B.shift j)) =
      (if Cartesian.time 2 p ≤ a then g.Φ p else g'.Φ p)
    have h0 : g.Φ (p+B.shift j) = g.Φ p := h.coordinate j p
    have h1 : g'.Φ (p+B.shift j) = g'.Φ p := h'.coordinate j p
    rw [time_shift_pressure,h0,h1]
  exact ⟨ht',⟨fun s hs z hz => (hG s hs z hz).1,h'.cutoff,h.solution,hPer⟩,
    fun s hs z => (hG s hs z z.property).2⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.physical_prefix_timePaste
