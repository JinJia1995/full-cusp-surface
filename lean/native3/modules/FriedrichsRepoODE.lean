import FriedrichsApproximateRhs

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped NNReal ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
variable (hr : 0 < r) (i : ℕ) (hp : r ≤ p / 2) (hq : r ≤ q / 2)
variable (f : Cylinder3 p q → E) (hf : AEStronglyMeasurable f volume)
variable (A : Fin 3 → E → E →L[ℝ] E)
variable (K L : Fin 3 → ℝ≥0) (hA : ∀ j, LipschitzWith (L j) (A j))
variable (hK : ∀ j x, ‖A j x‖ ≤ K j)
variable (b : Fin 3 → L2Cylinder p q E)

def repoApproximateRhs : L2Cylinder p q E → L2Cylinder p q E :=
  approximateRhs (Cusp.Cartesian.kernel hr i)
    ((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).continuous
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq) f hf A K L hA hK
    (fun j => repoDerivativeCLM hr i hp hq (Pi.single j (1 : ℝ))) b

theorem repoApproximateRhs_local_solution (u₀ : L2Cylinder p q E) :
    ∃ τ > (0 : ℝ), ∃ U : ℝ → L2Cylinder p q E, U 0 = u₀ ∧
      ∀ t ∈ Ioo (-τ) τ,
        HasDerivAt U (repoApproximateRhs hr i hp hq f hf A K L hA hK b (U t)) t := by
  unfold repoApproximateRhs
  exact approximateRhs_local_solution _ _ _ _ _ _ _ _ _ _ _ _ _ _

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoApproximateRhs_local_solution
