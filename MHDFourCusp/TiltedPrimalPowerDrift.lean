import MHDFourCusp.TiltedPrimalTrace
import MHDFourCusp.TiltedPowerDrift

/-! The raw state-position words tolerate a larger growth exponent
than the full packed words. The argument uses the actual fixed-cut
density and requires no cutoff comparison on the interior core. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter MeasureTheory
open PressureEnergy (Box event vec)
open PressureRows (Chart)
open Recovery.Product (pulledScaledDensity)
open scoped ContDiff

private theorem append_word (β γ : Word) (f : Point → Q) :
    jet (β++γ) f = jet γ (jet β f) := by
  induction β generalizing f with
  | nil => rfl
  | cons j β ih => rw [List.cons_append,jet_cons,jet_cons,ih]

private theorem trace_path_deriv {b : Box} {f : Point → Q} (β : Word)
    (z : Cell b) (s : ℝ) (hf : ContDiffAt ℝ ∞ f (event s z)) :
    HasDerivAt (fun t => jet β f (event t z))
      (jet (β++[none]) f (event s z)) s := by
  have he : HasDerivAt (fun t => event t z) (vec .t) s := by
    simpa only [one_smul] using
      ((hasDerivAt_id' s).smul_const (vec .t)).add_const (Cartesian.spatial 2 z)
  rw [append_word]
  exact ((jet_smooth hf β).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s he

/-- The admissible energy growth exponent is strictly below two.
This is a drift result conditional on the fixed-cut clock and energy
envelope, not a proof of either premise. -/
theorem raw_word_drift_from_cut_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : Chart) (F : Point → Point) (ε E₀ α c : ℝ) (N : ℕ)
      (m : ℝ → ℝ), 0 ≤ E₀ → α < 2 → 16 ≤ N → Time.Clock m b.start b.stop c →
      (∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, 0 ≤ q.J (F (event s z))) →
      (∀ s ∈ Icc b.start b.stop, ∃ U : Set Point, IsOpen U ∧
        (∀ z : Cell b, event s z ∈ U) ∧
        ContDiffOn ℝ ∞ (state q ∘ F) U ∧ ContDiffOn ℝ ∞ (q.Φ ∘ F) U) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity q F ε N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E₀*(m b.start / m s)^α) →
      ∀ t ∈ Icc b.start b.stop, ∀ z : Cell b, ∀ β : Word, β.length ≤ 13 →
        let K := C*Real.sqrt E₀*m b.start^(α/2)
        ‖jet β (primalTrace q F) (event t z) -
          jet β (primalTrace q F) (event b.start z)‖ ≤
          Time.potential (α/2) K c (m b.start) - Time.potential (α/2) K c (m t) := by
  obtain ⟨C,hC,hcut⟩ := cut_primal_from_scaled_energy b hwidth
  refine ⟨C,hC,?_⟩
  intro q F ε E₀ α c N m hE₀ hα hN hclock hJ hSmooth hEnergy t ht z β hβ
  dsimp only
  let path := fun s => jet β (primalTrace q F) (event s z)
  let E := fun s => ∫ y : Cell b, pulledScaledDensity q F ε N (m s) (event s y)
    ∂Cusp.Cell.cellVolume b.lo b.hi
  have hder (s : ℝ) (hs : s ∈ Icc b.start b.stop) :
      HasDerivAt path (jet (β++[none]) (primalTrace q F) (event s z)) s := by
    obtain ⟨U,ho,hz,hS,hX⟩ := hSmooth s hs
    have hSa := hS.contDiffAt (ho.mem_nhds (hz z))
    have hXa := hX.contDiffAt (ho.mem_nhds (hz z))
    exact trace_path_deriv β z s
      ((traceState.contDiff.contDiffAt.comp _ hSa).add
        (tracePosition.contDiff.contDiffAt.comp _ hXa))
  have hc : Time.Clock m b.start t c := hclock.restrict le_rfl ht.1 ht.2
  have hpath : ContinuousOn path (Icc b.start t) :=
    fun s hs => (hder s ⟨hs.1,hs.2.trans ht.2⟩).continuousAt.continuousWithinAt
  have hcap (s : ℝ) (hs : s ∈ Ico b.start t) :
      E s ≤ E₀*(m b.start / m s)^α := (hEnergy s ⟨hs.1,hs.2.le.trans ht.2⟩).2
  have hw (s : ℝ) (hs : s ∈ Ico b.start t) :
      ∃ w, HasDerivWithinAt path w (Ici s) s ∧ ‖w‖ ≤ C * m s ^ (-(0:ℝ)) * Real.sqrt (E s) := by
    have hs' : s ∈ Icc b.start b.stop := ⟨hs.1,hs.2.le.trans ht.2⟩
    obtain ⟨U,ho,hz,hS,hX⟩ := hSmooth s hs'
    refine ⟨_,(hder s hs').hasDerivWithinAt,?_⟩
    simp only [neg_zero, Real.rpow_zero, mul_one]
    exact hcut q F s (m s) ε N U (β++[none]) (hclock.pos s hs') hN (by simp)
      (by simp only [List.length_append,List.length_singleton]; omega)
      (hJ s hs') ho hz hS hX (hEnergy s hs').1 z
  change ‖path t-path b.start‖ ≤ _
  simpa only [zero_add] using
    power_drift_from_envelope hc hC hE₀ (β := 0) (by linarith) hpath hcap hw

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_word_drift_from_cut_energy
