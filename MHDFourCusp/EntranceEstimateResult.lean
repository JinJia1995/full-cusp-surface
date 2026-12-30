import MHDFourCusp.EntranceEstimateIntegral

/-!
# Three forms of the estimates on the same cell

We keep the order and the bound for the interior products free. This
allows the user to test the two numerical margins without taking a
supremum of the unknown high derivatives in the interior. We also
give an unconditional finite version on each compact regular cell.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.PressureWord.Top (Tube)
open MHD.PressureWord
open scoped ContDiff

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M H K G A S Λ ν₀ Δ : ℝ} {B : Box}
open MHD.PressureWord.Hierarchy (energy augmented direct sliceSup damping)
open MHD.PressureWord.Closing (Constants)
open MHD.PressureEnergy (event)
open MHD.PressureWord.Top (μ)
variable {n n₀ : ℕ} {A₀ G₀ Y₀ Z₀ E I X Y Z O J S₀ : ℝ}


structure EstimatesFor (i : Family) (ε ρ δ L κ M A₀ G₀ Y₀ Z₀ : ℝ)
    (n₀ : ℕ) (B : Box) (f : PressureRows.Chart) : Prop where
  embedding : ∃ O ≥ (0:ℝ), Sobolev.Embeds B O
  estimate : ∀ n ≥ max 16 n₀, ∀ S ≥ (1:ℝ), ∀ p : Plan i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n,
    p.Test B f ∧ ∀ A, Edge B f δ n A →
      (∃ ψ, LowerMatrix.Profile ψ p.width ∧ p.Differential B f ψ A) ∧
      (Interior B f n S → p.Integrated B f A)
  finite : ∀ n ≥ max 16 n₀, ∃ S ≥ (1:ℝ), ∃ A > (0:ℝ),
    Interior B f n S ∧ Edge B f δ n A ∧
    ∀ p : Plan i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n, p.Integrated B f A


variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hδ : 0 < δ) (hχ : B.χ = cutoff δ)
  (m : Incoming q ρ δ L κ M K H A₀ G₀ Y₀ Z₀ n₀ B u w)
include h g hg hd hf hδ hχ m


theorem incoming_estimates :
    EstimatesFor i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ n₀ B (chart u w ρ) := by
  refine ⟨Sobolev.embedding (entrance_width hδ hf),?_,?_⟩
  · intro n _ S _ p
    exact ⟨p.criterion h g hg hd hf hδ hχ m,fun _ ha =>
      ⟨p.apply h g hg hd hf hδ hχ m ha,p.integrated h g hg hd hf hδ hχ m ha⟩⟩
  · intro n _
    obtain ⟨S,hs,hi⟩ := interior_finite m.strip n
    obtain ⟨A,ha,hb⟩ := finite_slice m.strip n
    have he := edge_of_slice hb δ
    exact ⟨S,hs,A,ha,hi,he,fun p => p.integrated h g hg hd hf hδ hχ m he hi⟩


end MHDFourCusp.Terminal.EntranceCell
end
