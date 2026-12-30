import MHDFourCusp.GeneralCapUniform
import MHDFourCusp.GeneralPencilPole
import MHDFourCusp.TiltedRestart27Vertical

/-!
# Lower bounds for compression on the original approximate solutions
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

open FullBoundary (Problem Development Greatest)
open CartesianEnergy.FiniteLimit (along value lowerDomain)
variable {ρ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
    {u : ∀ i, Development (Cauchy.problem S (g₁ i))}
    {v : Development (Cauchy.problem S g₀)} {W₀ : Cauchy.Height}
open FullAtlas (event)
open FullCover (Angles)
open PressureRows (Chart label)
open PressureWord.Top.Joint.Fiber (Budget ContactGraph impact_at_angle)
open CartesianEnergy.FiniteLimit (cap_small cap_admissible cap_room cap_center cap clock_limit chosen)
variable {t₀ X w κ a₀ b₀ W₁ : ℝ} {q₀ : Chart} {S₀ : Angles → ℝ} {Y₀ : Angles → Point}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point}
variable {A₁ X₁ : ℕ → Angles → ℝ} {T₁ Z₁ : Angles → ℝ}
open PressureRows (Eigen)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth coreWidth_pos)
variable {a₀' : PencilBounds} {i : Family} {e : Eigen} {D₀ τ₀ : ℝ} {m₀ : ℕ}

open PressureRows (D db)
open CartesianEnergy.FiniteLimit (vertical_pole vertical_exclusion)
open PressureWord.Top.Joint.Fiber (ambient poleCost tubeLow tubeLow_pos tubeHigh tubeHigh_pos)


def PoleReady (i : Family) (b : PencilBounds) (ε : ℝ) : Prop :=
  ∃ L > (0:ℝ), ∀ {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {e : Eigen} {β τ₀ X D₀ : ℝ} {m₀ : ℕ} {S₀ : Angles → ℝ} {Y₀ : Angles → Point},
    MeasuredPencil u i b e β ε τ₀ X m₀ D₀ S₀ Y₀ → S ⊆ Ω →
      ∀ z, ∀ t ∈ Ico (τ₀-ε^50) (τ₀-ε^50+S₀ z), ∀ x,
        |x-PressureRows.label (Y₀ z)| < coreWidth i b.k b.w.Δ*ε^6 →
        1 ≤ poleCost (tubeLow i b.k) (tubeHigh i b.w) L ε (τ₀-ε^50+S₀ z-t)
          (x-PressureRows.label (Y₀ z)) * (e.scaled ε).ℓ (PressureRows.D db u.sol (event t x z))

theorem pole_ready (i : Family) (b : PencilBounds) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), PoleReady i b ε := by
  obtain ⟨L,hL,ev⟩ := b.w.core_pole_at i b.curve b.radius b.cost
  filter_upwards [ev] with ε pay
  refine ⟨L,hL,?_⟩
  intro S g u e β τ₀ X D₀ m₀ S₀ Y₀ p press
  let h := p.lift press
  exact pay h.pencil h.positive h.width h.left h.right h.branch h.src h.row h.entry

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.pole_ready
