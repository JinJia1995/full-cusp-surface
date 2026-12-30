import MHDFourCusp.HighCauchy
import MHDFourCusp.TiltedRestart27Prefix

/-!
# The physical interval furnished by the incoming cell
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary
open MHD MHD.Pressure Regional Set Filter Topology
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open PressureRows (forward label db)
open Compression

variable {ε R ρ L δ κ M K H V G I Z J Λ A W X : ℝ} {q n n₀ : ℕ}
  {τ a x : Family → ℝ} {U : PlaneRays.Profile} {i : Family}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {B : Box} {g : PressureRows.Chart}

theorem Cell.automatic_prefix (c : Cell q ρ L κ M K B u w) :
    B.stop ∈ physicalPrefixes (perturbedProblem ε ξ) B (chart u w ρ) := by
  refine ⟨B.time,c.strip,?_⟩
  intro s hs z
  have h := c.points s hs z z.property
  exact ⟨u,h.inside,h.germ⟩

namespace HighCell
variable (c : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X B u w)
include c

theorem automatic_prefix :
    B.stop ∈ physicalPrefixes (perturbedProblem ε ξ) B (chart u w ρ) :=
  c.toCell.automatic_prefix

end HighCell
end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.HighCell.automatic_prefix
