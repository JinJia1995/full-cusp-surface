import MHDFourCusp.TiltedRawRateDrift
import MHDFourCusp.TiltedPrimalSlots
import MHDFourCusp.TiltedPrimalPowerDrift

/-! Pay the drift of the exact active-rate numerator by the actual
cut energy. All comparisons use a single label between the entrance
and the later tilted cut. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter MeasureTheory
open PressureRows (Chart Eigen D Axis db dy)
open PressureEnergy (Box event)
open Recovery.Product (pulledScaledDensity)
open Divergence (dt)
open scoped ContDiff Topology

def rawDriftBudget (m : ℝ → ℝ) (a s c E₀ α C : ℝ) : ℝ :=
  let K := C * Real.sqrt E₀ * (m a)^(α/2)
  Time.potential (α/2) K c (m a) - Time.potential (α/2) K c (m s)

theorem raw_rate_drift_paid_by_energy (b : Box) (hwidth : b.lo 0 < b.hi 0) :
    ∃ C C₀ : ℝ, 0 ≤ C ∧ 0 ≤ C₀ ∧
    ∀ (q : Chart) (e : Eigen) (ε E₀ α c : ℝ) (N : ℕ)
      (m : ℝ → ℝ) (hε : 0 < ε) (hE₀ : 0 ≤ E₀) (hα : α < 2)
      (hN : 16 ≤ N) (hclock : Time.Clock m b.start b.stop c) (he : q.e = e.scaled ε)
      (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
      (ht : t dt = 1) (hb : t db = 0) (hy : ∀ i : Axis, t (dy i) = 0)
      (htg : ∀ y (v : ℝ), g (y+v • dt) = g y),
      let F := affineClock t d₀ g
      (∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, 0 ≤ q.J (F (event s z))) →
      (∀ s ∈ Icc b.start b.stop, ∃ U : Set Point, IsOpen U ∧
        (∀ z : Cell b, event s z ∈ U) ∧
        ContDiffOn ℝ ∞ (state q ∘ F) U ∧ ContDiffOn ℝ ∞ (q.Φ ∘ F) U) →
      (∀ s ∈ Icc b.start b.stop,
        let d := fun z : Cell b => pulledScaledDensity q F ε N (m s) (event s z)
        Integrable d (Cusp.Cell.cellVolume b.lo b.hi) ∧
        (∫ z : Cell b, d z ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E₀*(m b.start/m s)^α) →
      ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, ∀ G G₁ L : ℝ,
        0 ≤ G → 0 ≤ G₁ → 0 ≤ L →
        let x₀ := event b.start z
        let x := event s z
        (∀ y ∈ ({x₀,x} : Set Point), ContDiffAt ℝ 2 g y ∧ D dt g y = 0 ∧
          (∀ᶠ w in 𝓝 y, D db g w = 0) ∧ g y ≠ 0) →
        (∀ y ∈ ({x₀,x} : Set Point), q.Valid (F y) ∧ e.Regular (q.args (F y))) →
        (∀ i : Axis, |rawClockSlope t g x i| ≤ G) →
        (∀ i : Axis, |D (dy i) g x₀/g x₀| ≤ G₁) →
        (let v := rawRateInput q ε (F x)
         let v₀ := rawRateInput q ε (F x₀)
         |rawRateEval e v-rawRateEval e v₀| ≤ L*‖v-v₀‖) →
        |rawRateNumerator q (F x)-rawRateNumerator q (F x₀)| ≤
          L*((1+G)*rawDriftBudget m b.start s c E₀ α C +
            ((s-b.start)*G₁)*(C₀*Real.sqrt E₀))/ε := by
  obtain ⟨C,hC,hdrift⟩ := raw_word_drift_from_cut_energy b hwidth
  obtain ⟨C₀,hC₀,hcut⟩ := cut_primal_from_scaled_energy b hwidth
  refine ⟨C,C₀,hC,hC₀,?_⟩
  intro q e ε E₀ α c N m hε hE₀ hα hN hclock he t d₀ g ht hb hy htg
  dsimp only
  intro hj hU hE s hs z G G₁ L hG hG₁ hL
  intro hg hQ hslope hslope₁ hLip
  let F := affineClock t d₀ g
  let x₀ := event b.start z
  let x := event s z
  let r := s-b.start
  let δ := rawDriftBudget m b.start s c E₀ α C
  let A := C₀ * Real.sqrt E₀
  have ha : b.start ∈ Icc b.start b.stop := left_mem_Icc.mpr b.time
  have hreg (u : ℝ) (hu : u ∈ Icc b.start b.stop) :
      ContDiffAt ℝ ∞ (state q ∘ F) (event u z) ∧ ContDiffAt ℝ ∞ (q.Φ ∘ F) (event u z) := by
    obtain ⟨U,ho,hz,hS,hX⟩ := hU u hu
    exact ⟨hS.contDiffAt (ho.mem_nhds (hz z)),hX.contDiffAt (ho.mem_nhds (hz z))⟩
  have hd (β : Word) (hβ : β.length ≤ 2) :
      ‖jet β (primalTrace q F) x-jet β (primalTrace q F) x₀‖ ≤ δ :=
    hdrift q F ε E₀ α c N m hE₀ hα hN hclock hj hU hE s hs z β (hβ.trans (by decide))
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hd [] (by simp))
  have d (β : Word) (hβ : β.length ≤ 2) :
      ‖jet β (q.U ∘ F) x-jet β (q.U ∘ F) x₀‖ ≤ δ ∧
      ‖jet β (q.Φ ∘ F) x-jet β (q.Φ ∘ F) x₀‖ ≤ δ := by
    have hd' := raw_primal_component_increments q F β x x₀
      (hreg s hs).1 (hreg b.start ha).1 (hreg s hs).2 (hreg b.start ha).2
    exact ⟨hd'.1.trans (hd β hβ),hd'.2.trans (hd β hβ)⟩
  have e₀ (β : Word) (hβ : β ∈ ([[none],[some 0,none]] : List Word)) :
      ‖jet β (q.U ∘ F) x₀‖ ≤ A ∧ ‖jet β (q.Φ ∘ F) x₀‖ ≤ A := by
    have hin : β = [none] ∨ β = [some 0,none] := by simpa using hβ
    have hpos : 0 < β.length := by rcases hin with h | h <;> simp [h]
    have hlen : β.length ≤ 14 := by rcases hin with h | h <;> simp [h]
    obtain ⟨U,ho,hz,hS,hX⟩ := hU b.start ha
    have hm := hclock.pos b.start ha
    have hcap := (hE b.start ha).2
    rw [div_self hm.ne',Real.one_rpow,mul_one] at hcap
    have hh := (hcut q F b.start (m b.start) ε N U β hm hN hpos hlen
      (hj b.start ha) ho hz hS hX (hE b.start ha).1 z).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcap) hC₀)
    have hp := raw_primal_component_bounds q F β x₀ (hreg b.start ha).1 (hreg b.start ha).2
    exact ⟨hp.1.trans hh,hp.2.trans hh⟩
  have hex : x₀+r • dt = x := by
    change b.start • PressureEnergy.vec .t + Cartesian.spatial 2 z +
      (s-b.start) • PressureEnergy.vec .t = s • PressureEnergy.vec .t + Cartesian.spatial 2 z
    rw [sub_smul]
    abel
  have res := raw_rate_drift_fixed_label q e ε t d₀ g x₀ r hε (sub_nonneg.mpr hs.1)
    he ht hb hy htg δ G G₁ A L hδ hG hG₁ (mul_nonneg hC₀ (Real.sqrt_nonneg _)) hL
  rw [hex] at res
  exact res hslope hslope₁ hg hQ (fun β hβ => (d β hβ).1)
    (fun β hβ => (d β hβ).2) (fun β hβ => (e₀ β hβ).1) (fun β hβ => (e₀ β hβ).2) hLip

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_drift_paid_by_energy
