import MHDFourCusp.PrefixRestartUniqueness
import MHDFourCusp.HighRateProgress
import MHDFourCusp.ClockVariationTube

/-! Any two physical prefixes issued from the same pressure face
have the same pressure-graph germs on their overlap. This applies
even if their Cartesian fields are represented by different Cauchy
developments at different points. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary MHD MHD.PressureWord Set Filter Topology
open PressureRows (label)
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped Topology

theorem physical_prefix_graph_overlap {P : FullBoundary.Problem 2 State}
    {u : Development P} (hU : Greatest u) {B : Box} {g g' : PressureRows.Chart}
    {T T' : ℝ} (hT : T ∈ physicalPrefixes P B g) (hT' : T' ∈ physicalPrefixes P B g')
    (ha : 0 < B.start) (he : g.e = g'.e)
    (h₀ : ∀ z ∈ Icc B.lo B.hi, g.Φ (event B.start z) = g'.Φ (event B.start z)) :
    ∀ t ∈ Icc B.start (min T T'), ∀ z ∈ Icc B.lo B.hi,
      g.Φ =ᶠ[𝓝 (event t z)] g'.Φ := by
  obtain ⟨ht,h,hrepr⟩ := hT
  obtain ⟨ht',h',hrepr'⟩ := hT'
  obtain ⟨c,hg⟩ := h.fixed_gauge
  obtain ⟨c',hg'⟩ := h'.fixed_gauge
  have hL (t : ℝ) (hs : t ∈ Icc B.start (min T T')) : t ∈ Icc B.start T :=
    ⟨hs.1,hs.2.trans (min_le_left _ _)⟩
  have hR (t : ℝ) (hs : t ∈ Icc B.start (min T T')) : t ∈ Icc B.start T' :=
    ⟨hs.1,hs.2.trans (min_le_right _ _)⟩
  have hMeet (t : ℝ) (hs : t ∈ Icc B.start (min T T'))
      (z : PressureEnergy.Space) (hz : z ∈ Icc B.lo B.hi)
      (hx : g.graph (event t z) = g'.graph (event t z)) :
      g.u =ᶠ[𝓝 (g.graph (event t z))] g'.u := by
    obtain ⟨d,hd,hd₁⟩ := hrepr t (hL t hs) ⟨z,hz⟩
    obtain ⟨d',hd',hd₂⟩ := hrepr' t (hR t hs) ⟨z,hz⟩
    rw [← hx] at hd' hd₂
    have htime : 0 < Cartesian.time 2 (g.graph (event t z)) := by
      rw [PressureRows.Chart.graph,map_add,map_smul,show Cartesian.time 2 PressureRows.db = 0 from by
        simp [PressureRows.db,Divergence.dx,Cartesian.time,Cartesian.e],smul_zero,add_zero,
        ClockVariation.space_event,FullAtlas.time_event]
      exact ha.trans_le hs.1
    refine hd₁.trans (EventuallyEq.trans ?_ hd₂.symm)
    filter_upwards [d.nhds_of_pos hd htime,d'.nhds_of_pos hd' htime] with p hp hp'
    exact ((hU d).2 hp).symm.trans ((hU d').2 hp')
  intro t hs z hz
  have hx : g.graph (event B.start z) = g'.graph (event B.start z) := by
    simp only [PressureRows.Chart.graph,h₀ z hz]
  have ha' : B.start ≤ min T T' := le_min ht ht'
  have hfield := (hMeet _ (left_mem_Icc.mpr ha') z hz hx).self_of_nhds
  have hc : c = c' := by
    have hh := (hg B.start (left_mem_Icc.mpr ht) z hz).self_of_nhds
    have hh' := (hg' B.start (left_mem_Icc.mpr ht') z hz).self_of_nhds
    unfold PressureRows.Chart.U at hh hh'
    rw [hfield,hx,he,hh'] at hh
    linarith only [hh]
  have hg'' := hg'
  rw [← hc] at hg''
  exact pressure_trace_germ_unique ha' he
    (fun s hs => h.smooth s (hL s hs) z hz)
    (fun s hs => h'.smooth s (hR s hs) z hz)
    (fun s hs => hg s (hL s hs) z hz)
    (fun s hs => hg'' s (hR s hs) z hz)
    (fun s hs => hMeet s hs z hz) (h₀ z hz) t hs

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.physical_prefix_graph_overlap
