import MHDFourCusp.GeneralCapLocal
import MHDFourCusp.GeneralArrivalMaximal

/-!
# Local control on a spacelike extension of the initial region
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

variable {ρ : ℝ} {S : Set State} {η : ℕ → Space → State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
  {v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}
open CartesianEnergy.FiniteLimit (local_limit)
variable {W₀ : MHDFourCusp.Cauchy.Height}

/-- A smooth patch only needs to be available eventually along the
same filter used for the original physical approximation. -/
def Patch {P₀ : ℕ → Problem 2 State} (u : ∀ i, Development (P₀ i)) (β c : ℝ)
    (z : Point) : Prop :=
  ∃ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ, p ∈ (u i).dom ∧
    ContDiffAt ℝ ∞ (u i).sol p ∧ (u i).sol p ∈ Metric.closedBall (background β) c ∧
    ∀ α : PressureWord.Word, α.length ≤ 12 → ‖PressureWord.jet α (u i).sol p‖ ≤ H

def InteriorLimit {P₀ : ℕ → Problem 2 State} (u : ∀ i, Development (P₀ i)) (β c : ℝ)
    (V : Field) (z : Point) : Prop :=
  let f := fun i => (u i).sol
  (∀ᶠ i in along, z ∈ (u i).dom) ∧ V z ∈ Metric.closedBall (background β) c ∧
    ContDiffAt ℝ 11 V z ∧ Tendsto (fun i => f i z) along (𝓝 (V z)) ∧
    Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ V z)) ∧
    ∀ α : PressureWord.Word, α.length ≤ 11 →
      Tendsto (fun i => PressureWord.jet α (f i) z) along (𝓝 (PressureWord.jet α V z))

theorem Patch.limit {P₀ : ℕ → Problem 2 State} {u : ∀ i, Development (P₀ i)}
    {z : Point} (h : Patch u β c z) :
    InteriorLimit u β c (value fun i => (u i).sol) z := by
  obtain ⟨δ,hδ,H,hH,p⟩ := h
  exact local_limit (d := u) (K := 11) (by decide) hδ hH p

theorem before_patch (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) c G U (u i)) (hL : 0 ≤ L)
    (safe : Metric.closedBall (background β) c ⊆ Ω) (hN : 15 ≤ N) (hG : Continuous G)
    {z : Point} (ht : 0 < clock z) (hz : clock z < lowered G (ε^50/2) (axis z)) :
    Patch u β c z := by
  obtain ⟨H,hH,estimate⟩ := uniform_jets ref arr hL safe (by omega)
  have above : ∀ᶠ y in 𝓝 z, clock y < G (axis y)-ε^50/2 :=
    clock.continuous.continuousAt.eventually_lt
      ((hG.comp axis.continuous).sub continuous_const).continuousAt hz
  obtain ⟨δ,hδ,nb⟩ := Metric.mem_nhds_iff.mp
    (above.and (clock.continuous.continuousAt.eventually (lt_mem_nhds ht)))
  refine ⟨δ,hδ,H,hH,Eventually.of_forall fun i y hy => ?_⟩
  have pos : 0 < clock y := (nb hy).2
  have mem : y ∈ lowerDomain G ε := ⟨pos.le,(nb hy).1⟩
  exact ⟨(arr i).inside mem,(arr i).smooth y mem pos,(arr i).range _ mem,
    fun α ha => estimate i y mem pos α (by omega)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Patch.limit
#print axioms MHDFourCusp.MHD.General.Comparison.before_patch
