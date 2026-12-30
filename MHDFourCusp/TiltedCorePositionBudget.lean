import MHDFourCusp.TiltedRawRateEntryScale
import MHDFourCusp.TiltedBufferedLabelRestart

/-! A fixed physical collar width needs control of position itself,
not a pointwise estimate of the normalized residual. The physical
position drift is paid by the same actual-cut energy envelope. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledDensity)
open scoped ContDiff Topology

/-- Uniform displacement of each labelled normal position on the
whole positive prefix; the bound loses no inverse spacing. -/
theorem pulled_primal_drift_from_cut_energy (b : Box) (hw : b.lo 0 < b.hi 0) :
    ∃ C ≥ (0 : ℝ),
    ∀ (q : Chart) (F : Point → Point) (ε E₀ α c : ℝ) (N : ℕ) (m : ℝ → ℝ),
      0 ≤ E₀ → α < 2 → 16 ≤ N → Time.Clock m b.start b.stop c →
      (∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, 0 ≤ q.J (F (event s z))) →
      (∀ s ∈ Icc b.start b.stop, ∃ U : Set Point, IsOpen U ∧
        (∀ z : Cell b, event s z ∈ U) ∧
        ContDiffOn ℝ ∞ (state q ∘ F) U ∧ ContDiffOn ℝ ∞ (q.Φ ∘ F) U) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity q F ε N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E₀*(m b.start / m s)^α) →
      ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b,
        let budget := C*Real.sqrt E₀*m b.start/(c*(1-α/2))
        ‖q.U (F (event s z))-q.U (F (event b.start z))‖ ≤ budget ∧
        |q.Φ (F (event s z))-q.Φ (F (event b.start z))| ≤ budget := by
  obtain ⟨C,hC,hdrift⟩ := raw_word_drift_from_cut_energy b hw
  refine ⟨C,hC,?_⟩
  intro q F ε E₀ α c N m hE₀ hα hN hclock hJ hS hE s hs z
  have ha : b.start ∈ Icc b.start b.stop := left_mem_Icc.mpr b.time
  obtain ⟨U,ho,hz,hU,hΦ⟩ := hS s hs
  obtain ⟨V,hvo,hvz,hV,hΨ⟩ := hS b.start ha
  have hb := hdrift q F ε E₀ α c N m hE₀ hα hN hclock hJ hS hE s hs z [] (by simp)
  change ‖jet [] (primalTrace q F) (event s z) -
    jet [] (primalTrace q F) (event b.start z)‖ ≤ rawDriftBudget m b.start s c E₀ α C at hb
  obtain ⟨hU',hΦ'⟩ := raw_primal_component_increments q F [] (event s z) (event b.start z)
    (hU.contDiffAt (ho.mem_nhds (hz z))) (hV.contDiffAt (hvo.mem_nhds (hvz z)))
    (hΦ.contDiffAt (ho.mem_nhds (hz z))) (hΨ.contDiffAt (hvo.mem_nhds (hvz z)))
  have hs' := hb.trans (raw_drift_budget_le m b.start s c E₀ α C hC hα hclock.rate
    (hclock.pos b.start ha) (hclock.pos s hs))
  refine ⟨hU'.trans hs',?_⟩
  rw [← Real.norm_eq_abs]
  exact hΦ'.trans hs' 

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.pulled_primal_drift_from_cut_energy
