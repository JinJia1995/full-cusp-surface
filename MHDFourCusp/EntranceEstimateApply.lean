import MHDFourCusp.EntranceEstimatePlan

/-!
# The closed inequality on a cell of the physical solution

The geometric signs, the spectral shift, the core and the exterior
floor are consequences of the entrance construction. The two inputs
in the differential estimate are the product bound on the slice and
the ordinary derivative bound on the outer half of the label interval.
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


def floor := LowerMatrix.floor (lower i) p.Δ
def price (η T : ℝ) := p.k.high +
  LowerTest.fee n Y₀ p.k.L₁ p.k.L₂ (productBound i ρ L κ M G₀ S) p.k.P
    (fraction i*ε) η T * Hierarchy.constant Y₀ Z₀
def boundary (B : Box) (A : ℝ) := Hierarchy.collarPrice B n p.k.collar A
def load (B : Box) (A E : ℝ) :=
  Sobolev.load B E (p.price p.floor p.ν₀) (p.boundary B A)
def height := p.ν₀/ε
def width := p.Δ*ε^2

theorem floor_pos : 0 < p.floor := LowerMatrix.floor_pos (lower_pos i) p.design.width

def Differential (B : Box) (f : PressureRows.Chart) (ψ : ℝ → ℝ) (A : ℝ) :=
  ∀ s ∈ Ico B.start B.stop, sliceSup B f n S s →
    ∃ v, HasDerivWithinAt (Hierarchy.energy B f ψ p.height n) v (Ici s) s ∧
    v + 1/2 * damping B f ψ p.height (fraction i*ε) (fraction i*ε) n s ≤
      p.price (p.floor*ε^4) p.height * μ B f s ^ (-(9:ℝ)/10) *
        augmented B f ψ p.height n s + p.boundary B A

variable (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
  (g : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
  (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hδ : 0 < δ) (hχ : B.χ = cutoff δ)
  (m : Incoming q ρ δ L κ M K H A₀ G₀ Y₀ Z₀ n₀ B u w)
include h g hg hd hf hδ hχ m


theorem apply (ha : Edge B (chart u w ρ) δ n A) :
    ∃ ψ, LowerMatrix.Profile ψ p.width ∧ p.Differential B (chart u w ρ) ψ A := by
  obtain ⟨ψ,hψ,hT,hb,hr⟩ := p.design.prepare m.energy.top m.energy.low
    p.k.first.large p.recovery.test.metric h.time.pos h.time.small le_rfl p.floor_pos
      (label_exterior h g hg hd hf p.design.width)
  have hc := entrance_collar h g hg hd hf hδ hχ ha
  refine ⟨ψ,hψ,fun s hs hh => ?_⟩
  exact Closing.Constants.differential (q := chart u w ρ) p.k p.recovery hT hb
    m.toCell.small m.ends (mul_pos (fraction_pos i) h.time.pos)
    (mul_pos p.floor_pos (pow_pos h.time.pos _)) (div_pos p.design.strength h.time.pos).le hr
    hs hh (hc.flux hb (Ico_subset_Icc_self hs))

end Plan
end MHDFourCusp.Terminal.EntranceCell
end
