import MHDFourCusp.GeneralCapPatch

/-!
# The physical solution and one fixed approximating sequence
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

def Reached (u : ∀ i, Development (Cauchy.problem S (g₁ i))) (β ρ : ℝ)
    (v : Development (Cauchy.problem S g₀)) (z : Point) : Prop :=
  z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background β) (ρ/2) ∧
    Tendsto (fun i => (u i).sol z) along (𝓝 (v.sol z)) ∧
    (0 < clock z → InteriorLimit u β (ρ/2) v.sol z)

structure CapBase (u : ∀ i, Development (Cauchy.problem S (g₁ i))) (β ε ρ : ℝ)
    (G : ℝ → ℝ) (v : Development (Cauchy.problem S g₀)) : Prop where
  hood : Cauchy.Neighborhood (Metric.ball (background β) ρ)
  wide : Metric.ball (background β) ρ ⊆ S
  pos : 0 < ρ
  greatest : Greatest v
  physical : Slab.Physical v
  floor : ∀ y, 0 < lowered G (ε^50/2) y
  regular : Cauchy.Regular (Metric.ball (background β) ρ) g₀
    (fun x _ => lowered G (ε^50/2) x) (value fun i => (u i).sol)
  early : ∀ z ∈ lowerDomain G ε, (∀ i, z ∈ (u i).dom) ∧
    value (fun i => (u i).sol) z ∈ Metric.closedBall (background β) (ρ/2) ∧
    Tendsto (fun i => (u i).sol z) along (𝓝 (value (fun i => (u i).sol) z))
  patches : ∀ z ∈ lowerDomain G ε, 0 < clock z → Patch u β (ρ/2) z

theorem InteriorLimit.congr {z : Point} (h : InteriorLimit u β c V z)
    (eq : W =ᶠ[𝓝 z] V) : InteriorLimit u β c W z := by
  refine ⟨h.1,by rw [eq.eq_of_nhds]; exact h.2.1,h.2.2.1.congr_of_eventuallyEq eq,?_,?_,?_⟩
  · rw [eq.eq_of_nhds]
    exact h.2.2.2.1
  · rw [eq.fderiv_eq (𝕜 := ℝ)]
    exact h.2.2.2.2.1
  intro α hα
  rw [(PressureWord.jet_congr eq α).eq_of_nhds]
  exact h.2.2.2.2.2 α hα

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.InteriorLimit.congr
