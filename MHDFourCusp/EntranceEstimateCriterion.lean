import MHDFourCusp.EntranceEstimateApply

/-!
# The entrance criterion with the physical clock and the physical cells

All hypotheses about the multiplier and the coefficient range are
removed. The remaining high-order inputs are ordinary derivatives at
the entrance, the outer-half derivatives and two numerical tests.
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


namespace Plan
variable (p : Plan i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n)


def growth (B : Box) (A E : ℝ) :=
  ShortStrip.high (cap i L ρ) (fraction i) (p.load B A E) ε

def change (i : Family) (L ρ ε Y Z : ℝ) (B : Box) (O A E : ℝ) :=
  ShortStrip.low (cap i L ρ) (fraction i)
    (Sobolev.factor B O A (Hierarchy.constant Y Z * E)) ε

structure Margins (B : Box) (O A I E Z : ℝ) : Prop where
  energy : 0 ≤ E
  bound : Sobolev.constant B O A (Hierarchy.constant Y₀ Z₀ * E) Z ≤ S
  high : Hierarchy.constant Y₀ Z₀ * Hierarchy.input B n I B.start + p.growth B A E < E
  low : I + change i L ρ ε Y₀ Z₀ B O A E ≤ Z

def Success (B : Box) (f : PressureRows.Chart) (O A E Z : ℝ) :=
  ∃ ψ, LowerMatrix.Profile ψ p.width ∧ ∀ s ∈ Icc B.start B.stop,
    Sobolev.Improved B f ψ p.height n S E Z (p.growth B A E)
      (change i L ρ ε Y₀ Z₀ B O A E) s ∧
    direct B f n s ≤ Hierarchy.constant Y₀ Z₀ * E

def Test (B : Box) (f : PressureRows.Chart) :=
  ∀ O A I E Z : ℝ, Sobolev.Embeds B O → 0 ≤ O →
    Edge B f δ n A → Hierarchy.sliceBound B f n I B.start →
    p.Margins B O A I E Z → p.Success B f O A E Z

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hδ : 0 < δ) (hχ : B.χ = cutoff δ)
  (m : Incoming q ρ δ L κ M K H A₀ G₀ Y₀ Z₀ n₀ B u w)
include h g hg hd hf hδ hχ m


theorem criterion : p.Test B (chart u w ρ) := by
  intro O A I E Z emb hO he hi r
  have hw := entrance_collar h g hg hd hf hδ hχ he
  have hj := label_exterior h g hg hd hf p.design.width
  exact Closing.Constants.criterion (q := chart u w ρ) p.k p.recovery m.energy.top
    m.energy.low m.toCell.small m.ends p.design le_rfl h.time.small p.floor_pos hj emb hO
    hw hi r.energy r.bound m.clock.scale le_rfl le_rfl r.high r.low

/-- A single finite bound suffices to exhibit an actual differential
inequality on each compact incoming cell. This bound can depend on
the solution. It is not used to infer the two entrance margins. -/
theorem finite : ∃ A > (0:ℝ), ∃ ψ, LowerMatrix.Profile ψ p.width ∧
    p.Differential B (chart u w ρ) ψ A := by
  obtain ⟨A,hA,hb⟩ := finite_slice m.strip n
  exact ⟨A,hA,p.apply h g hg hd hf hδ hχ m (edge_of_slice hb δ)⟩

end Plan
end MHDFourCusp.Terminal.EntranceCell
end
