import MHDFourCusp.HighRateProgress
import MHDFourCusp.HighDriftBarrier
import MHDFourCusp.ClockVariationTube

/-! Value closeness on a physical prefix is inherited by its original
Cauchy development. Only the actual zeroth-word drift is used. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Cusp Cusp.FullBoundary MHD MHD.PressureWord Set Filter Topology
open PressureEnergy (Box event)
open TerminalTrace (through)
open scoped ContDiff Topology

theorem physical_prefix_ball {P : FullBoundary.Problem 2 State}
    {B : Box} {g : PressureRows.Chart} {T : ℝ} (hT : T ∈ physicalPrefixes P B g)
    {u : Development P} (hU : Greatest u) (ha : 0 < B.start) {h₀ : B.start ≤ T}
    {ε A : ℝ} (hNear : Near (through B T h₀) g ε)
    (hBase : ∀ z ∈ Icc B.lo B.hi, u.sol (g.graph (event B.start z)) ∈ Metric.closedBall rest A)
    {t : ℝ} (ht : t ∈ Icc B.start T) {z : PressureEnergy.Space} (hz : z ∈ Icc B.lo B.hi) :
    u.sol (g.graph (event t z)) ∈ Metric.closedBall rest (A+2*ε^5) := by
  have h₁ := (physical_prefix_representation hT hU (ha.trans_le ht.1) ht hz).2.1.self_of_nhds
  have h₂ := (physical_prefix_representation hT hU ha (left_mem_Icc.mpr h₀) hz).2.1.self_of_nhds
  have hDiff : ‖g.u (g.graph (event t z))-g.u (g.graph (event B.start z))‖ ≤ 2*ε^5 := by
    have hd := hNear t ht ⟨z,hz⟩ [] (by decide)
    exact (norm_fst_le (state g (event t z)-state g (event B.start z))).trans hd
  rw [h₁,h₂] at hDiff
  have hn := Metric.mem_closedBall.mp (hBase z hz)
  rw [dist_eq_norm] at hn
  apply Metric.mem_closedBall.mpr
  rw [dist_eq_norm]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith only [hDiff,hn])

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.physical_prefix_ball
