import MHDFourCusp.CollarOldRoof

/-! The roof used for comparison is the actual lowered arrival roof,
at the endpoint of the previously proved regular graph estimates. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullBoundary MHD MHD.CartesianEnergy RegularCost Set Filter Topology
open scoped Topology
variable {ε F B m L K : ℝ} {N q p n : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
  {τ x : Family → ℝ} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)}

theorem actual_roof_data (arr : Arrival N q F p T U u)
    (ref : RegularCost.Reference N ε B m L n T U τ x)
    (he : 0 < ε) (hN : 3 ≤ N) (hsmall : ε^q/2+L*ε ≤ K) :
    let R := lowered T (ε^50/2)
    (∀ x, 0 < R x) ∧ (∀ x y, R x-R y ≤ |x-y|/2) ∧
    Cauchy.under (longRoof R) ⊆ u.dom ∧
    MapsTo u.sol (Cauchy.under (longRoof R)) (Metric.closedBall rest K) := by
  dsimp only
  have hh : ε^50/2 ∈ Icc (ε^50/2) (ε^50) := ⟨le_rfl,show ε^50/2 ≤ ε^50 by linarith only [pow_nonneg he.le 50]⟩
  have g := ref.graphs _ hh
  refine ⟨fun y => (div_pos (div_pos Family.rightFast.τ_pos (by norm_num)) he).trans_le (g.lower y),
    fun x y => ?_,arr.inside,arr.old_roof_ball ref he hN hsmall⟩
  have h := g.slope x y
  linarith only [h]

end MHDFourCusp.CollarRoof
end
#print axioms MHDFourCusp.CollarRoof.actual_roof_data
