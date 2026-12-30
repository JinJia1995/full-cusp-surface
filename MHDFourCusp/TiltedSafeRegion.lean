import MHDFourCusp.TiltedContactSpacelike
import MHDFourCusp.CollarOldRoof
import MHDFourCusp.FirstWindow

/-!
# Causal restriction and the magnetic constraint on the actual subgraph

Only the restriction has to be twice differentiable throughout its
interior. No global smoothness of the entire maximal development is
used to transport the constraint across the new collars.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp FullBoundary Set Filter Topology Regional
open Cauchy (Height Admissible)
open scoped ContDiff

theorem constraint_under {ε r : ℝ} {ξ : PressureEnergy.Space → State}
    {u : Development (perturbedProblem ε ξ)} {R : Height}
    (ball : Ball r) (adm : Admissible R) (inside : Cauchy.under R ⊆ u.dom)
    (safe : MapsTo u.sol (Cauchy.under R) (Metric.closedBall rest r))
    (reg : ∀ p ∈ Cauchy.under R, 0 < clock p → ContDiffAt ℝ 2 u.sol p)
    (zero : ∀ z, Divergence.datumDiv ξ z = 0) :
    ∀ p ∈ Cauchy.under R, MaterialPath.physicalDiv u p = 0 := by
  let piece : Development (perturbedProblem ε ξ) := {
    dom := Cauchy.under R
    sol := u.sol
    nonneg := fun _ hz => hz.1
    relative := adm.relative
    initial := fun _ ht => ⟨ht.ge,ht.trans_lt (adm.positive _ _)⟩
    segment := by
      intro z hz s hs
      simp only [Cauchy.under,mem_setOf_eq,Cauchy.top,vertical,
        FullAtlas.time_event,FullAtlas.long_event,FullAtlas.transverse_event]
      exact ⟨hs.1,hs.2.trans_lt hz.2⟩
    periodic := by
      intro i z
      change Cauchy.shift i z ∈ Cauchy.under R ↔ _
      simp only [Cauchy.under,mem_setOf_eq,Cauchy.shift_time,adm.periodic]
    shift := fun i z hz => u.shift i z (inside hz)
    safe := fun _ hz => u.safe (inside hz)
    trace := u.trace
    smooth := fun z hz => u.smooth z (inside hz)
    solves := fun z hz => u.solves z (inside hz)
    complete := complete_below_graph (Cauchy.top R) (by norm_num : (0:ℝ) < 7/4)
      (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num) adm.slope
      (fun _ h₀ ht => ball.speed ε ξ _ (safe ⟨h₀,ht⟩)) }
  exact MaterialPath.constraint_from_perturbation piece (Subset.refl Ω)
    (fun z hz ht => reg z hz ht) (by rw [unwrap]; exact zero)

theorem safe_early {r c : ℝ} (hr : 0 < r) (hc : 0 < c) {N : ℕ} (hN : 3 ≤ N) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ {q p : ℕ} {F : ℝ} {ξ : PressureEnergy.Space → State}
        {u : Development (perturbedProblem ε ξ)}, 1 ≤ q → Arrival N q F p T U u →
        MapsTo u.sol (openRoof (RegularCost.lowered T (ε^50/2))) (Metric.closedBall rest c) := by
  obtain ⟨_,_,L,_,_,_,_,refs⟩ := RegularCost.regular_reference N hr
  have tiny : ∀ᶠ e in 𝓝 (0:ℝ), e/2+L*e < c :=
    (show ContinuousAt (fun x : ℝ => x/2+L*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hc)
  filter_upwards [refs,tiny.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one]
    with ε ref small he D C T U τ a x g q p F ξ u hq arr
  exact arr.old_roof_ball (ref g) he.1 hN ((add_le_add_right
    (div_le_div_of_nonneg_right (pow_le_of_le_one he.1.le he.2 (by omega : q ≠ 0))
      (by norm_num : (0:ℝ) ≤ 2)) _).trans small.le)

end MHDFourCusp.MHD.CartesianEnergy
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.constraint_under
#print axioms MHDFourCusp.MHD.CartesianEnergy.safe_early
