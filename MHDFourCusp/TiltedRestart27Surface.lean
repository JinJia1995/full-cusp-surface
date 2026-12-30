import MHDFourCusp.TiltedRestart27Shifted
import MHDFourCusp.TiltedMovingExpansion
import MHDFourCusp.Timing

/-!
# Angular regularity and strict order of the limiting physical graphs

The order and separation are proved afresh from their quantitative
margins. A sequence of merely strict inequalities would not suffice
for this passage to the limit.
-/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 8800
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD Regional
open FullCover (Angles)
open MHD.PressureRows (label)
open MHD.CartesianEnergy.FiniteLimit (value along shifted_limit)
open MHD.Linearized (timingData)
open Cauchy (SurfaceData OrderedEvents corrected_order)
open scoped ContDiff

def limitTime (ε : ℝ) (τ : Family → ℝ) (S : ℕ → Family → Angles → ℝ) : SurfaceData :=
  fun i => value (fun j z => τ i-ε^50 + S j i z)

def limitPlace (Y : ℕ → Family → Angles → Divergence.Point) : SurfaceData :=
  fun i => value (fun j z => PressureRows.label (Y j i z))

theorem regular_surfaces (C : Family → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r : ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile} {τ a x : Family → ℝ}
      {S : ℕ → Family → Angles → ℝ} {Y : ℕ → Family → Angles → Divergence.Point},
      Ready ε 1 D r C T U τ a x →
      (∀ j i, let t := fun z => τ i-ε^50+S j i z
              let p := fun z => PressureRows.label (Y j i z)
              (∀ k z, p (Terminal.turn k z) = p z) ∧
              ContDiff ℝ 11 t ∧ ContDiff ℝ 11 p ∧
              ∀ z n, n ≤ 11 →
                ‖iteratedFDeriv ℝ n (fun y => t y-τ i) z‖ ≤ ε^16 ∧
                ‖iteratedFDeriv ℝ n (fun y => p y-x i) z‖ ≤ ε^16) →
      let time := limitTime ε τ S
      let place := limitPlace Y
      let B := PlaneEndpoint.budget C+3
      OrderedEvents time place ∧
      ∀ i : Family,
        let eT := fun y => time i y - (i.τ/ε + (timingData i).σ)
        let eX := fun y => place i y - (i.c*time i y + (timingData i).ξ)
        ContDiff ℝ 10 (time i) ∧ ContDiff ℝ 10 (place i) ∧
        (∀ j z, place i (Terminal.turn j z) = place i z) ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j eT z‖ ≤ B*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ B*ε) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eT z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eX z‖) ≤ 22*B*ε ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖ ≤ ε^16) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖) ≤ ε^2 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,sum_comparison,
    corrected_order (fun i => (timingData i).σ) (fun i => (timingData i).ξ)
      (PlaneEndpoint.budget C+3)] with ε he sum order
  intro D r T U τ a x S Y h info time place B
  suffices result :
      ∀ i : Family,
        let eT := fun y => time i y - (i.τ/ε + (timingData i).σ)
        let eX := fun y => place i y - (i.c*time i y + (timingData i).ξ)
        ContDiff ℝ 10 (time i) ∧ ContDiff ℝ 10 (place i) ∧
        (∀ j z, place i (Terminal.turn j z) = place i z) ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j eT z‖ ≤ B*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ B*ε) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eT z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eX z‖) ≤ 22*B*ε ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖ ≤ ε^16) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖) ≤ ε^2 by
    refine ⟨order time place ?_ ?_,result⟩
    · intro i z
      have low := ((result i).2.2.2.1 z 0 (by decide)).1
      rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at low
    · intro i z
      have low := ((result i).2.2.2.1 z 0 (by decide)).2
      rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at low
  intro i eT eX
  obtain ⟨st,_,bt⟩ := shifted_limit (fun j z => τ i-ε^50+S j i z) (a := τ i)
    (C := ε^16) (fun j => (info j i).2.1)
    (fun j z n hn => ((info j i).2.2.2 z n hn).1)
  obtain ⟨sp,_,bp⟩ := shifted_limit (fun j z => PressureRows.label (Y j i z)) (a := x i)
    (C := ε^16) (fun j => (info j i).2.2.1)
    (fun j z n hn => ((info j i).2.2.2 z n hn).2)
  have periodic (k z) : place i (Terminal.turn k z) = place i z := by
    change limUnder along (fun j => PressureRows.label (Y j i (Terminal.turn k z))) =
      limUnder along (fun j => PressureRows.label (Y j i z))
    exact congrArg (limUnder along) (funext fun j => (info j i).1 k z)
  have fees (z n) (hn : n ≤ 10) :=
    And.intro (bt z n hn) (bp z n hn)
  obtain ⟨leading,total⟩ := plane_expansion ⟨he.1,he.2.le⟩
    (h.formation.endpoints.close i) st sp fees
  exact ⟨st,sp,periodic,leading,total,fees,sum fees⟩

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.regular_surfaces
