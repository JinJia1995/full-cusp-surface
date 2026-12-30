import MHDFourCusp.ClockVariationTube
import MHDFourCusp.PressureTracePrefix
import MHDFourCusp.PressureChartGermTransfer

/-!
# Physical prefixes and their representation in a greatest development

These three elementary facts precede both the regular-prefix energy
argument and the construction of an atlas. In particular the physical
membership argument requires no a priori estimate on a prefix.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary MHD MHD.PressureWord Set Filter Topology
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped ContDiff Topology

def physicalPrefixes (P₁ : FullBoundary.Problem 2 State) (B : Box)
    (g : PressureRows.Chart) : Set ℝ :=
  {t | ∃ ht : B.start ≤ t,
    Strip (through B t ht) g id ∧
    ∀ s ∈ Icc B.start t, ∀ z : Top.Cell B, ∃ d : Development P₁,
      g.graph (event s z) ∈ d.dom ∧ g.u =ᶠ[𝓝 (g.graph (event s z))] d.sol}

theorem physical_prefix_representation {P : FullBoundary.Problem 2 State}
    {B : Box} {g : PressureRows.Chart} {T : ℝ} (hT : T ∈ physicalPrefixes P B g)
    {u : Development P} (hU : Greatest u) {t : ℝ} (ht₀ : 0 < t)
    (ht : t ∈ Icc B.start T) {z : PressureEnergy.Space} (hz : z ∈ Icc B.lo B.hi) :
    let p := g.graph (event t z)
    p ∈ u.dom ∧ g.u =ᶠ[𝓝 p] u.sol ∧ ContDiffAt ℝ ∞ u.sol p := by
  obtain ⟨ht₁,h,hrep⟩ := hT
  obtain ⟨d,hd,hd'⟩ := hrep t ht ⟨z,hz⟩
  have htime : 0 < Cartesian.time 2 (g.graph (event t z)) := by
    rw [PressureRows.Chart.graph,map_add,map_smul,show Cartesian.time 2 PressureRows.db = 0 from by
      simp [PressureRows.db,Divergence.dx,Cartesian.time,Cartesian.e],smul_zero,add_zero,
      ClockVariation.space_event,FullAtlas.time_event]
    exact ht₀
  have he : g.u =ᶠ[𝓝 (g.graph (event t z))] u.sol := hd'.trans (by
    filter_upwards [d.nhds_of_pos hd htime] with w hw
    exact ((hU d).2 hw).symm)
  exact ⟨(hU d).1 hd,he,(h.smooth t ht z hz).physical.congr_of_eventuallyEq he.symm⟩

theorem time_shift_pressure (B : Box) (j : Fin 2) (p : Point) :
    Cartesian.time 2 (p+B.shift j) = Cartesian.time 2 p := by
  rw [map_add,Box.shift,map_smul]
  have hh : Cartesian.time 2 (PressureEnergy.vec (.y j)) = 0 := by
    simp [PressureEnergy.vec,Cartesian.time,Cartesian.e]
  rw [hh,smul_zero,add_zero]

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.physical_prefix_representation
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.time_shift_pressure
