import MHDFourCusp.TiltedRawFirstJet
import MHDFourCusp.TiltedRawRateEntryScale

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter MeasureTheory
open PressureRows (Chart D Axis db dy)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledDensity)
open Divergence (dt)
open scoped ContDiff Topology

/-- Carry the unscaled first physical jets on each actual fixed-label
slice from their entrance values. This does not charge the local
Sobolev loss of the normalized residual to the Piola defect. -/
theorem raw_first_jets_paid_by_cut_energy (b : Box) (hw : b.lo 0 < b.hi 0) :
    ∃ C ≥ (0 : ℝ),
    ∀ (q : Chart) (F : Point → Point) (ε E₀ α c A : ℝ) (N : ℕ) (m : ℝ → ℝ),
      0 ≤ E₀ → α < 2 → 16 ≤ N → Time.Clock m b.start b.stop c →
      (∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, 0 ≤ q.J (F (event s z))) →
      (∀ s ∈ Icc b.start b.stop, ∃ U : Set Point, IsOpen U ∧
        (∀ z : Cell b, event s z ∈ U) ∧
        ContDiffOn ℝ ∞ (state q ∘ F) U ∧ ContDiffOn ℝ ∞ (q.Φ ∘ F) U) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity q F ε N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E₀*(m b.start / m s)^α) →
      (∀ z : Cell b, ∀ i : Index, ‖jet [i] (q.U ∘ F) (event b.start z)‖ ≤ A) →
      ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, ∀ i : Index,
        ‖jet [i] (q.U ∘ F) (event s z)‖ ≤
          A + C*Real.sqrt E₀ * m b.start/(c*(1-α/2)) := by
  obtain ⟨C,hC,hdrift⟩ := raw_word_drift_from_cut_energy b hw
  refine ⟨C,hC,?_⟩
  intro q F ε E₀ α c A N m hE₀ hα hN hclock hJ hS hE hentry s hs z i
  have ha : b.start ∈ Icc b.start b.stop := left_mem_Icc.mpr b.time
  obtain ⟨U,ho,hz,hU,hΦ⟩ := hS s hs
  obtain ⟨V,hvo,hvz,hV,hΨ⟩ := hS b.start ha
  have hb := hdrift q F ε E₀ α c N m hE₀ hα hN hclock hJ hS hE s hs z [i] (by simp)
  change ‖jet [i] (primalTrace q F) (event s z) -
    jet [i] (primalTrace q F) (event b.start z)‖ ≤ rawDriftBudget m b.start s c E₀ α C at hb
  have hi := raw_primal_component_increments q F [i] (event s z) (event b.start z)
    (hU.contDiffAt (ho.mem_nhds (hz z))) (hV.contDiffAt (hvo.mem_nhds (hvz z)))
    (hΦ.contDiffAt (ho.mem_nhds (hz z))) (hΨ.contDiffAt (hvo.mem_nhds (hvz z)))
  let u := jet [i] (q.U ∘ F) (event s z)
  let u₀ := jet [i] (q.U ∘ F) (event b.start z)
  change ‖u‖ ≤ _
  have hb' := raw_drift_budget_le m b.start s c E₀ α C hC hα hclock.rate
    (hclock.pos b.start ha) (hclock.pos s hs)
  rw [show u = u₀+(u-u₀) by abel]
  exact (norm_add_le _ _).trans (add_le_add (hentry z i) (hi.1.trans (hb.trans hb')))

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_first_jets_paid_by_cut_energy
