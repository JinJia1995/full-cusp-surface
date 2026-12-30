import MHDFourCusp.EntranceTheorem

/-!
# The physical pressure gradient on each of the four strips

The normalization fixes its sign. The formula below evaluates a
derivative in physical space, at the physical position of the new
pressure label. It holds with the original magnetic constraint.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection)
open MHD.CartesianEnergy (Arrival perturbedProblem openRoof clock spaceJet Word)
open RegularCost (lowered)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b : ℝ} {N q p P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}

open MHD.PressureRows (pressureX forward db label)
variable {y : Y 2} {l : ℝ}

def pressureGradient (V : Divergence.Field) (z : Space 2) :=
  fderiv ℝ V z db MHD.p

theorem pressure_identity {V : Divergence.Field} {z : Space 2} {e : PressureRows.Eigen}
    {φ : Divergence.Scalar} {c m : ℝ} (h : (PressureRows.Chart.mk V φ e).Patch c z)
    (he : e.ℓ = row m) (hm : m ≠ 0) :
    PressureRows.D db φ (forward V e.ℓ c z) * pressureGradient V z = m := by
  have hj := h.spacing (h.smooth_at.differentiableAt (by decide)) h.pressure_pos.ne'
  have hp : 0 < pressureX e.ℓ (jetAt V z) := h.pressure_pos
  have hx : pressureX e.ℓ (jetAt V z) = m⁻¹*pressureGradient V z := by
    rw [he]; rfl
  change PressureRows.D db φ (forward V e.ℓ c z) = (pressureX e.ℓ (jetAt V z))⁻¹ at hj
  rw [hj]
  have h₁ : pressureGradient V z = pressureX e.ℓ (jetAt V z) * m := by
    rw [hx]; field_simp
  rw [h₁,inv_mul_cancel_left₀ hp.ne']

namespace EntranceStrip
variable (g : EntranceStrip N q ρ u d w t)
include g

theorem signed (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let f := actualChart u w ρ t
    f.J (event s l y) * pressureGradient u.sol (f.graph (event s l y)) = ε * Pressure.slope i := by
  obtain ⟨hp,he,_⟩ := g.at_level hs hl y
  have hh := pressure_identity hp.toPatch t.branch.signed w.ne
  rw [he] at hh
  have h₀ : (actualChart u w ρ t).graph (event s l y) =
      w.base (s,oldLabel u w ρ s l y) y := by
    rw [← he]; exact hp.center
  dsimp only
  rw [h₀]
  exact hh

theorem gradient (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (h : Threshold ε ρ ζ) (hq : 28 ≤ q)
    (hs : s ∈ interior (Times ε τ i)) (hl : |l| < ρ/2) (y : Y 2) :
    let f := actualChart u w ρ t
    let A := ε * |Pressure.slope i|
    let B := ε*(τ i-s)+l^2
    A/(upper i * B) ≤ |pressureGradient u.sol (f.graph (event s l y))| ∧
    |pressureGradient u.sol (f.graph (event s l y))| ≤ A/(lower i * B) := by
  have ha := g.shape hg h hq hs hl y
  have hj := g.signed hs hl y
  have hp := h.positive
  have hh : 0 < ε*(τ i-s)+l^2 :=
    add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr
      (g.incoming _ (interior_subset hs)).2)) (sq_nonneg _)
  have he := congrArg abs hj
  rw [abs_mul,abs_of_pos ((mul_pos (lower_pos i) hh).trans_le ha.1),
    abs_mul,abs_of_pos hp] at he
  dsimp only
  rw [div_le_iff₀ (mul_pos (upper_pos i) hh),le_div_iff₀ (mul_pos (lower_pos i) hh),
    ← he,mul_comm ((actualChart u w ρ t).J _)]
  exact ⟨mul_le_mul_of_nonneg_left ha.2 (abs_nonneg _),
    mul_le_mul_of_nonneg_left ha.1 (abs_nonneg _)⟩

end EntranceStrip
end MHDFourCusp.Terminal
end
