import MHDFourCusp.GeneralCapBase

/-!
# Local limits on disks at a chosen finite order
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

def DiskPatch (k : ℕ) {P₀ : ℕ → Problem 2 State} (u : ∀ i, Development (P₀ i)) (β c : ℝ)
    (z : Point) : Prop :=
  ∃ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ, p ∈ (u i).dom ∧
    ContDiffAt ℝ ∞ (u i).sol p ∧ (u i).sol p ∈ Metric.closedBall (background β) c ∧
    ∀ α : PressureWord.Word, α.length ≤ k+1 → ‖PressureWord.jet α (u i).sol p‖ ≤ H

def DiskLimit (k : ℕ) {P₀ : ℕ → Problem 2 State} (u : ∀ i, Development (P₀ i)) (β c : ℝ)
    (V : Field) (z : Point) : Prop :=
  let f := fun i => (u i).sol
  (∀ᶠ i in along, z ∈ (u i).dom) ∧ V z ∈ Metric.closedBall (background β) c ∧
    ContDiffAt ℝ (↑k : WithTop ℕ∞) V z ∧ Tendsto (fun i => f i z) along (𝓝 (V z)) ∧
    Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ V z)) ∧
    ∀ α : PressureWord.Word, α.length ≤ k →
      Tendsto (fun i => PressureWord.jet α (f i) z) along (𝓝 (PressureWord.jet α V z))

theorem DiskPatch.limit (hk : 2 ≤ k) {P₀ : ℕ → Problem 2 State} {u : ∀ i, Development (P₀ i)}
    {z : Point} (h : DiskPatch k u β c z) :
    DiskLimit k u β c (value fun i => (u i).sol) z := by
  obtain ⟨δ,hδ,H,hH,p⟩ := h
  exact FiniteLimit.local_limit (d := u) (K := k) hk hδ hH p

theorem Patch.disk {P₀ : ℕ → Problem 2 State} {u : ∀ i, Development (P₀ i)}
    {z : Point} (h : Patch u β c z) (hk : k ≤ 11) : DiskPatch k u β c z := by
  obtain ⟨δ,hδ,H,hH,near⟩ := h
  refine ⟨δ,hδ,H,hH,near.mono ?_⟩
  intro j hj y hy
  obtain ⟨mem,sm,range,bound⟩ := hj y hy
  exact ⟨mem,sm,range,fun α hα => bound α (by omega)⟩

def ReachedAt (k : ℕ) (u : ∀ i, Development (Cauchy.problem S (g₁ i))) (β ρ : ℝ)
    (v : Development (Cauchy.problem S g₀)) (z : Point) : Prop :=
  z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background β) (ρ/2) ∧
    Tendsto (fun i => (u i).sol z) along (𝓝 (v.sol z)) ∧
    (0 < clock z → DiskLimit k u β (ρ/2) v.sol z)

theorem DiskLimit.congr {z : Point} (h : DiskLimit k u β c V z)
    (eq : W =ᶠ[𝓝 z] V) : DiskLimit k u β c W z := by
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
#print axioms MHDFourCusp.MHD.General.Comparison.DiskPatch.limit
#print axioms MHDFourCusp.MHD.General.Comparison.Patch.disk
#print axioms MHDFourCusp.MHD.General.Comparison.DiskLimit.congr
