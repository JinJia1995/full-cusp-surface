import MHDFourCusp.HighCauchy
import MHDFourCusp.HighPlaneResidualSquared

/-!
# A fixed low-order comparison for the actual incoming charts

Choose the comparison and residual constants before the final pressure
order. The tests are universal in the subsequent Cauchy order, comparison
precision, and in all witnesses of the regular arrival. Applying this to
the cell of a higher comparison does not choose a second development.
-/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology
open FullBoundary (Development)
open MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box)
open MHD.PressureWord (Word state jet)

theorem fixed_low_orders (p : OrderChoice.Setup) :
    ∃ L C : Family → ℝ, (∀ i, 1 ≤ L i ∧ 1 ≤ C i) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {i : Family} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {B : Box},
      13 + 4 ≤ N → 320 + 206*13 ≤ q →
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t →
      PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Fits ε (τ i) p.δ B →
      Cell q p.ρ p.L (p.κ i) (p.M i) (p.K i) B u w →
      Dilation.Measured B (chart u w p.ρ) w 13 (L i) ∧
      B.On (fun z => ∀ α : Word, α.length ≤ 13 →
        ‖(jet α (state (chart u w p.ρ)) z).2.2‖ ≤ (C i+1)*ε^2) := by
  obtain ⟨S,V,controlled⟩ := Regional.controlled
  choose L hL test using fun i => Dilation.high_test i 13 p.ρ p.L V p.radius
  choose C hC residual using fun i => Dilation.residual_test₂ i p.ρ p.L V 13
  have flat (i : Family) : ∀ᶠ ε : ℝ in 𝓝[>] 0, p.L * ε < (fixedSelection i).r :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using (fixedSelection i).radius))
  refine ⟨L,C,fun i => ⟨hL i,hC i⟩,?_⟩
  filter_upwards [controlled, eventually_all.mpr test, eventually_all.mpr residual,
    eventually_all.mpr flat] with ε control cmp res fit
  intro N q F p₀ P T U τ a x d ξ u i w t B hN hq H strip gap cell c
  exact ⟨(cmp i).apply (hL i) H strip gap hN hq ⟨S,control⟩ (fit i) p.width cell c,
    (cmp i).applyResidual₂_le (res i) le_rfl H strip gap hN hq ⟨S,control⟩
      (fit i) p.width cell c⟩

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.fixed_low_orders
