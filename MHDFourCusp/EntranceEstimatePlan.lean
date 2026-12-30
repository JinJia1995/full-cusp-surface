import MHDFourCusp.EntranceEstimateEdge

/-!
# Fixing the pressure test before the perturbation

We use the compact coefficient range and the shift tolerance already
proved for the four Cauchy cells. This keeps the comparison constant
independent of the Sobolev trial bound.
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


def capCurvature (i : Family) := 2*(Linearized.timingData i).curvature

def productBound (i : Family) (ρ L κ M G S : ℝ) :=
  Hierarchy.bigBound S (stateBound i ρ L κ M) (capCurvature i) G

abbrev ConstantsFor (i : Family) (ε ρ δ L κ M A G Y Z S : ℝ) (n : ℕ) :=
  Constants (branch i ε) rest κ (stateBound i ρ L κ M) A (fraction i * ε)
    (rangeSet κ (stateBound i ρ L κ M)) (allowance i) Y Z (capCurvature i) G S
    (collarFloor i δ) n

structure Plan (i : Family) (ε ρ δ L κ M A G Y Z S : ℝ) (n : ℕ) where
  B₁ : ℝ
  C₁ : ℝ
  recovery : Recovery.Bounds (branch i ε) rest κ (stateBound i ρ L κ M)
    (allowance i) B₁ Y Z C₁ (rangeSet κ (stateBound i ρ L κ M))
  k : ConstantsFor i ε ρ δ L κ M A G Y Z S n
  ν₀ : ℝ
  Δ : ℝ
  design : LowerMatrix.Plan k.G k.L₁ Z (fraction i)
    (LowerTest.level n (productBound i ρ L κ M G S) k.A k.L₂ Y Z) ν₀ Δ


theorem plans (hr : LowRadius i κ H) (hε : 0 < ε) (hd : 0 < δ)
    (ha : 0 < A₀)
    (o : Orders i ε κ (stateBound i ρ L κ M) A₀ Y₀ Z₀ O n₀)
    (G₀ : ℝ) (hn : max 16 n₀ ≤ n) (hS : 1 ≤ S) :
    Nonempty (Plan i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n) := by
  obtain ⟨B₁,C₁,g⟩ := hr.toRadius.recovery hε o.comparison
  obtain ⟨reg,dom,_⟩ := hr.toRadius.region hε (stateBound i ρ L κ M)
  have hn₀ := (le_max_right _ _).trans hn
  have he := o.high n hn₀
  have ht := o.low n hn₀
  obtain ⟨Γ,hΓ,hg⟩ := Hierarchy.high_on_range g dom o.coefficient o.pos.le
    (hr.toRadius.envelope ε) hr.bound he ht he.1 ha.le (capCurvature i) G₀ hS
  have hs (z) (hz : z ∈ rangeSet κ (stateBound i ρ L κ M)) := Top.form_smooth (dom z hz)
  obtain ⟨G,hg'⟩ := LowerMatrix.separation reg
  obtain ⟨L₁,hf⟩ := LowerMatrix.first reg dom A₀ G₀
  obtain ⟨L₂,hL,hb⟩ := LowerRows.uniform reg.compact g.test.regular hs A₀
  have hu : 1 ≤ productBound i ρ L κ M G₀ S := hS.trans (le_max_left _ _)
  obtain ⟨A,_,hl⟩ := Recovery.Product.lower_uniform n g.compact hu g.test.regular
  obtain ⟨P,hP,hp⟩ := Recovery.Product.uniform n g.compact hu g.test.regular
  obtain ⟨Λ,hΛ,hc⟩ := Hierarchy.collar_uniform g.compact g.test hs (collarFloor_pos i hd)
  let k : ConstantsFor i ε ρ δ L κ M A₀ G₀ Y₀ Z₀ S n :=
    ⟨Γ,hΓ,hg,G,hg',L₁,hf,L₂,hL,hb,A,hl,P,hP,hp,Λ,hΛ,hc,hS,
      (le_max_left _ _).trans hn,ht⟩
  obtain ⟨ν₀,Δ,design⟩ := LowerMatrix.plan k.G
    (LowerTest.level n (productBound i ρ L κ M G₀ S) k.A k.L₂ Y₀ Z₀)
    k.first.large g.test.metric (fraction_pos i)
  exact ⟨⟨B₁,C₁,g,k,ν₀,Δ,design⟩⟩

end MHDFourCusp.Terminal.EntranceCell
end
