import MHDFourCusp.GeneralSideFour
import MHDFourCusp.GeneralCapExclusion
import MHDFourCusp.GeneralRoofAssemble
import MHDFourCusp.GeneralCapExpansion

/-!
# Simultaneous prices for the true pressure branch and the roof
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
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
open PressureWord.Top.Joint.EntryEnergy (FourPencils FamilyBounds)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth coreWidth_pos)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData Admissible Height)
open CartesianEnergy.FiniteLimit (value)
variable {W₁ r₀ D₀ X τ₀ : ℝ} {m₀ : ℕ} {i : Family} {e : PressureRows.Eigen}
  {b₀ : PencilBounds} {a₀ : FamilyBounds β} {x : Family → ℝ}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {T₁ X₁ : Angles → ℝ}

def bandWidth (i : Family) (b : PencilBounds) (ε : ℝ) := windowWidth i b ε/2

structure SurfaceReady (i : Family) (b : PencilBounds) (ρ W₁ ε : ℝ) : Prop where
  columns : ColumnReady i b ρ W₁ ε
  pole : PoleReady i b ε
  lift : LiftReady (bandWidth i b ε) ε
  fit : bandWidth i b ε + ε^24 ≤ W₁
  location : ∀ {τ x : ℝ} {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point},
    (∀ j, PressureWord.Top.Joint.Fiber.Coordinates ε τ x (S₁ j) (Y₁ j)) →
    Located ε τ x (value (readings τ ε S₁)) (value (longitudes Y₁))

theorem surface_ready (i : Family) (b : PencilBounds) (hr : 0 < ρ) (hw : 0 < W₁) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), SurfaceReady i b ρ W₁ ε := by
  have wide := div_pos (coreWidth_pos i b.curve b.w.hΔ) (by norm_num : (0:ℝ)<64)
  filter_upwards [column_ready i b hr hw,pole_ready i b,lift_ready wide,located]
    with ε col pole slope price
  have eq : bandWidth i b ε = coreWidth i b.k b.w.Δ/64*ε^6 := by
    unfold bandWidth windowWidth
    ring
  refine ⟨col,pole,by rw [eq]; exact slope,?_,price⟩
  unfold bandWidth
  have pos := (mul_pos (by norm_num : (0:ℝ)<4) (pow_pos col.pos 50)).trans_le col.large
  linarith only [col.inside,col.width,pos]

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.surface_ready
