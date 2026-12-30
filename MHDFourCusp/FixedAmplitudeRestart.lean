import MHDFourCusp.HighCollarCenteredSlice
import MHDFourCusp.CollarRestartJets

/-! A uniform local physical restart for fixed amplitude and a
uniform finite derivative budget. Its amplitude condition depends
on the value bound alone and not on the derivative budget, which
may grow as the allowed positive spacing floor decreases. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD
open Cusp.FullShear Cusp.Chain
open MHD.CartesianEnergy (perturbedProblem spaceJet Ball)
open Cusp.LocalConstruction (centerJoin)
open FullBoundary (Development Greatest SpeedBound)
open CollarRoof (longRoof patchZone)
open scoped ContDiff Topology

theorem fixed_amplitude_physical_restart
    {ε η Ka r A : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hη : 0 < η) (heη : ε ≤ η/4)
    (hηa : η ≤ Ka) (ball : Ball Ka) (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω)
    (hr : 0 < r) (hA : 0 ≤ A) (m : ℕ) :
    ∃ S > (0:ℝ), ∃ C ≥ (0:ℝ),
      ∀ {ξ : PressureEnergy.Space → State} {R : ℝ → ℝ} {s c d : ℝ},
      (∀ x, 0 < R x) → (∀ x y, R x-R y ≤ |x-y|/2) →
      0 < s → d < S → (∀ x, |x-c| ≤ r → s < R x) →
      ∀ (u : Development (perturbedProblem ε ξ)), Greatest u →
      Cauchy.under (longRoof R) ⊆ u.dom →
      MapsTo u.sol (Cauchy.under (longRoof R)) (Metric.closedBall MHD.rest Ka) →
      SpeedBound (perturbedProblem ε ξ) MHD.metric (Metric.closedBall MHD.rest Ka) (7/4) →
      (∀ z : Strip.Point 2, |z 0| ≤ 2*r →
        let p := centerJoin s c z
        p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall MHD.rest (η/4) ∧
          ContDiffAt ℝ ∞ u.sol p ∧
          ∀ α : PressureWord.Word, α.length ≤ m+6 →
            ‖PressureWord.jet α (scaledField ε u.sol) p‖ ≤ A) →
      ∀ p ∈ patchZone s c r d, p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
        (∀ α : PressureWord.Word, α.length ≤ m →
          ‖PressureWord.jet α (scaledField ε u.sol) p‖ ≤ C) := by
  let K := (η/4)/ε
  let k := ‖Aug.lift (E := State) (W := ℝ)‖ * A + ‖Aug.extra (E := State) (W := ℝ)‖
  have hK : 0 ≤ K := div_nonneg (div_nonneg hη.le (by norm_num)) he.le
  have hk : 0 ≤ k := add_nonneg (mul_nonneg (norm_nonneg _) hA) (norm_nonneg _)
  obtain ⟨a,ha,hEq,S,hS,C,hC,hSolve⟩ :=
    CollarRoof.exterior_smooth_jets_on_greatest (K := K) (A := k) hK hk hr hη hΩ m
  have he' : ε ∈ Ioc 0 a := by
    refine ⟨he,?_⟩
    rw [hEq,le_div_iff₀ (show 0 < 2*(K+1) by positivity)]
    have hh : ε*(2*(K+1)) = η/2+2*ε := by
      dsimp only [K]
      field_simp [he.ne']
      <;> ring
    rw [hh]
    linarith only [heη]
  refine ⟨S,hS,C,hC,?_⟩
  intro ξ R s c d hR hSlope hs hd hSlab u hU hOld hOldVal hSpeed hData
  have hJ (z : Strip.Point 2) (hz : |z 0| ≤ 2*r) (β : List (Fin 3)) (hβ : β.length ≤ m+6) :
      ‖mixed (fun j : Fin 3 => (Pi.single j 1 : Strip.Point 2)) β
        (normalizedSlice s c ε u.sol) z‖ ≤ k := by
    have hD := hData z hz
    have he0 : |ε| ≤ 1 := by rw [abs_of_pos he]; exact he₁
    apply normalizedSlice_jets hD.2.2.1 he0 β
    have hj := hD.2.2.2 (β.map some) (by simpa using hβ)
    simpa [spaceJet,scaledField] using hj
  have hV (z : Strip.Point 2) (hz : |z 0| ≤ 2*r) :
      ‖Aug.physical (normalizedSlice s c ε u.sol z)‖ ≤ K := by
    have hh := Metric.mem_closedBall.mp (hData z hz).2.1
    rw [dist_eq_norm] at hh
    unfold normalizedSlice
    rw [Aug.physical_pair,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hh he.le
  exact hSolve he' hR hSlope hs hd hSlab u hU hOld hηa ball hOldVal hSpeed
    (fun z hz => normalizedSlice_smooth (hData z hz).2.2.1) hJ
    (fun z hz => normalizedSlice_period (hData z hz).1 0)
    (fun z hz => normalizedSlice_period (hData z hz).1 1) hV

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.fixed_amplitude_physical_restart
