import MHDFourCusp.TiltedRestart27Arrival
import MHDFourCusp.EntrancePreparation

/-!
# Uniform regular comparison for every ready plane reference

The reference can be chosen by the order-selection proof. A second
power provides a closed smallness condition of the existing form
`SmallData`. The strict open-ball theorem uses no such extra power.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open FullBoundary
open scoped ContDiff

theorem uniform_unbounded {N q : ℕ} {r : ℝ} (hN : 6 ≤ N) (hq : 2 ≤ q) (hr : 0 < r) :
    ∃ (F : ℝ) (p P : ℕ), 0 < F ∧ 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ ξ : Space → State, (ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) → SmallData N P ε ξ →
      (∀ z, Divergence.datumDiv ξ z = 0) →
      ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p T U u := by
  obtain ⟨B,m,L,n,_,_,_,hg⟩ := regular_reference N hr
  obtain ⟨F,p,P,hF,hh⟩ := regular_stability hN hq hr
  obtain ⟨c,ball⟩ := exists_ball
  refine ⟨F,p,P+2,hF,by omega,?_⟩
  filter_upwards [hh,hg,nearby_uniform ball.pos (L+8),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
      with ε he h₁ hc lt D C T U τ a x h ξ smooth small div
  have est : ComparisonFromData N q ε F p P T U := Stability.data (he h) h.formation.regular
  have hq' := pow_le_pow_of_le_one hc.1.le hc.2.1 hq
  have hP : ε^(P+1) ≤ ε := pow_le_of_le_one hc.1.le hc.2.1 (Nat.succ_ne_zero P)
  have gap : ε^(2*(P+2)) < ε^(2*(P+1)) := by
    rw [show 2*(P+2) = 2*(P+1)+2 by omega,pow_add]
    have he2 : ε^2 < 1 := by
      rw [sq]
      exact (mul_lt_of_lt_one_right hc.1 (show ε < 1 from lt)).trans lt
    exact mul_lt_of_lt_one_right (pow_pos hc.1 _) he2
  exact arrival_of_strict hN h hc.2.1 ball
    (by linarith only [hc.1,hc.2.2,hq',sq_nonneg ε])
    (by linarith only [hc.2.2,hP,sq_nonneg ε]) (h₁ h) (est.raise hc.1 hc.2.1)
    hF.le smooth.1 smooth.2 small.1 (small.2.trans_lt gap) div

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.uniform_unbounded
