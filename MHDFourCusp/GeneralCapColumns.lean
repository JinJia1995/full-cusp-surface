import MHDFourCusp.GeneralCapGeometry

/-!
# Common clock and physical column estimates through a single filter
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

structure MovingGeometry (t₀ ε X : ℝ) (A Y : ℕ → Angles → ℝ) : Prop where
  bounds : ∀ j z, A j z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50)
  periodic : ∀ j a, Function.Periodic (A j) (Pi.single a (2*Real.pi))
  slope : ∀ j y z, A j y-A j z ≤ 9/16*dist y z
  place : ∀ j z, |Y j z-X| ≤ ε^24

def CoreEstimates (u : ∀ i, Development (Cauchy.problem S (g₁ i))) (β ρ t₀ r : ℝ)
    (A Y : ℕ → Angles → ℝ) : Prop :=
  ∀ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ j z t x, t₀ < t → t+δ < A j z → |x-Y j z| < r →
    let y := event t x z
    y ∈ (u j).dom ∧ ContDiffAt ℝ ∞ (u j).sol y ∧
    (u j).sol y ∈ Metric.closedBall (background β) (ρ/2) ∧
    ∀ α : PressureWord.Word, α.length ≤ 12 → ‖PressureWord.jet α (u j).sol y‖ ≤ H

def CoveredAt (u : ∀ i, Development (Cauchy.problem S (g₁ i))) (β ρ : ℝ)
    (v : Development (Cauchy.problem S g₀)) (z : Point) : Prop :=
  ∃ W : Cauchy.Height, Cauchy.Admissible W ∧ z ∈ Cauchy.under W ∧
    ∀ p ∈ Cauchy.under W, Reached u β ρ v p

structure Columns (u : ∀ i, Development (Cauchy.problem S (g₁ i))) (β ρ : ℝ)
    (v : Development (Cauchy.problem S g₀)) (t₀ ε X w : ℝ)
    (A Y : ℕ → Angles → ℝ) (T Z : Angles → ℝ) : Prop where
  periodic : ∀ a, Function.Periodic T (Pi.single a (2*Real.pi))
  slope : ∀ y z, T y-T z ≤ 9/16*dist y z
  width : 0 < w
  time : ∀ z, T z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50)
  clocks : ∀ z, Tendsto (fun j => A j z) along (𝓝 (T z))
  place : ∀ z, |Z z-X| ≤ ε^24
  places : ∀ z, Tendsto (fun j => Y j z) along (𝓝 (Z z))
  cover : ∀ z y, |y-Z z| ≤ w/2 → ∀ t ∈ Ico 0 (T z), CoveredAt u β ρ v (event t y z)

theorem CoveredAt.reached {z : Point} (h : CoveredAt u β ρ v z) : Reached u β ρ v z := by
  obtain ⟨_,_,hz,all⟩ := h
  exact all z hz

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CoveredAt.reached
