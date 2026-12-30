import MHDFourCusp.HighEntrance
import MHDFourCusp.HighTrace
import MHDFourCusp.SmallFactorEnergy

/-!
# Ordinary higher derivatives on the four Cauchy cells

Both the derivative bound and the trace cost are chosen before the
amplitude. The regular comparison uses n+4 Cartesian derivatives and
precision at least 320+206 n. The top order n is fixed first. All
bounds apply to the same development and all admissible time prefixes.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD MHD.PlaneEquations MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (weighted jetAt Selection db)
open MHD.CartesianEnergy (Arrival perturbedProblem spaceJet)
open ClockVariation
open MHD.PressureEnergy (Box)
open MHD.PressureWord.Top (μ dJ)
open scoped ContDiff

variable {ε D r R ρ L F ζ s b l δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}


open MHD.CartesianEnergy (Localized SmallData)
open MHD.PressureWord

open MHD.PressureWord.SmallCoefficient (Low)

open OrderChoice (Setup)
open Dilation (Measured)

variable {n : ℕ} {A M H V J Y Z K G Λ : ℝ} {n₀ : ℕ} {B : Box}

/-- The constants on the right are independent of the perturbation.
The numerical constants in the product and boundary estimates of a
local plan are kept visible in its differential and integral bounds. -/
structure HighCell (n q : ℕ) (ρ δ L κ M K H V G Y Z J Λ : ℝ) (n₀ : ℕ)
    (A W X : ℝ) (B : Box) (u : Development (perturbedProblem ε ξ))
    (w : Reference ε 1 R U τ a x i) : Prop
    extends FixedCell q ρ δ L κ M K H V G Y Z J Λ n₀ B u w where
  derivatives : Measured B (chart u w ρ) w n A
  direct : ∀ s ∈ Icc B.start B.stop, Hierarchy.direct B (chart u w ρ) n s ≤ W
  trace : TerminalTrace.Controlled B (chart u w ρ) (fraction i * ε) X
  exact : ∀ p : LocalPlan i ε ρ δ L κ M V G Y Z A n (Λ*ε),
    ∃ ψ, LowerMatrix.Profile ψ p.width ∧ p.Differential B (chart u w ρ) ψ A ∧
      Closing.SpaceTime B (chart u w ρ) ψ p.height (fraction i*ε) (fraction i*ε) n
        (p.price (p.floor*ε^4) p.height) (p.boundary B A)

namespace HighCell
variable {W X : ℝ} (c : HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w)
include c

theorem incoming_cost (p : LocalPlan i ε ρ δ L κ M V G Y Z A n (Λ*ε)) :
    p.Integrated B (chart u w ρ) A := by
  obtain ⟨ψ,hψ,_,hs⟩ := c.exact p
  exact ⟨ψ,hψ,hs⟩

end HighCell

namespace OrderChoice.Setup
variable (p : Setup)

/-- The single perturbation is chosen after all constants on the incoming
cylinders have been fixed. I and Z are the comparison parameters in
the earlier unnormalized estimate. -/
def high_for (dataSet : (PressureEnergy.Space → State) → Prop)
    (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ) (A W X : Family → ℝ) :=
  ∃ T U τ a x d, ∃ I Z : Family → ℝ,
    p.cell N q ε F p₀ P T U τ a x d ∧
    (∀ i, SmallFactor.Admissible i p.ρ p.L (p.G i) n ε) ∧
    (∀ i, Nonempty (LocalPlan i ε p.ρ p.δ p.L (p.κ i) (p.M i)
      (p.V i) (p.G i) (I i) (Z i) (A i) n (p.O i*ε))) ∧
    ∀ ξ, dataSet ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∀ i, ∃ w : Reference ε 1 p.R U τ a x i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i w ∧
        ∃ t : Selection i (w.ch.state (τ i,a i)) (denom i ε),
          let f := actualChart u w p.ρ t
          let good := fun b => HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
            (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) b u w
          EntranceStrip N q p.ρ u d w t ∧ t.δ = (fixedSelection i).δ ∧
          StrongCompression i τ p.ρ p.L (p.A i) (p.B i) u f ∧ Rates ε p.ρ (p.K i) τ i f ∧
          good (box ε (τ i) p.label) ∧ ∀ b, Fits ε (τ i) p.δ b → b.χ = cutoff p.δ → good b

def high (n N q : ℕ) (ε F : ℝ) (p₀ P : ℕ) (A W X : Family → ℝ) :=
  p.high_for Localized n N q ε F p₀ P A W X

def all_orders_for (dataSet : (PressureEnergy.Space → State) → Prop) :=
  ∀ n ≥ p.n₀, ∃ A W X : Family → ℝ, (∀ i, 1 ≤ A i ∧ 0 < W i ∧ 0 < X i) ∧
    ∀ N ≥ n+4, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), p.high_for dataSet n N q ε F p₀ P A W X

def all_orders := p.all_orders_for Localized

set_option maxHeartbeats 850000 in
theorem higher_for (dataSet : (PressureEnergy.Space → State) → Prop)
    (h : p.realized_for dataSet) : p.all_orders_for dataSet := by
  intro n hn
  have hn' := (p.order .leftFast).size.trans hn
  obtain ⟨S,B,hreg⟩ := Regional.controlled
  choose A hA test using fun i => Dilation.high_test i n p.ρ p.L B p.radius
  choose W hW X hX bounds using fun i => trace_costs p.δ p.label (A i) (hA i) n hn'
  have flat (i : Family) : ∀ᶠ ε in 𝓝[>] (0:ℝ), p.L * ε < (fixedSelection i).r :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
        (by simpa using (fixedSelection i).radius))
  refine ⟨A,W,X,fun i => ⟨hA i,hW i,hX i⟩,?_⟩
  intro N hN q hq
  obtain ⟨F,k,P,hF,hP,proof⟩ := h N (by omega) q (by omega)
  refine ⟨F,k,P,hF,hP,?_⟩
  filter_upwards [proof,hreg,eventually_all.mpr test,eventually_all.mpr flat,
    SmallFactor.four p.ρ p.L p.G n] with ε hε hc ht hf ha
  obtain ⟨T,U,τ,a,x,d,I,Z,H,plans,sol⟩ := hε
  refine ⟨T,U,τ,a,x,d,I,Z,H,ha,fun i => plans i n hn (A i) (hA i),fun ξ loc sz div => ?_⟩
  obtain ⟨u,arr,hall⟩ := sol ξ loc sz div
  refine ⟨u,arr,fun i => ?_⟩
  obtain ⟨w,hg,t,g,hs,hw,hr,hc₀⟩ := hall i
  have result (b : Box) (fit : Fits ε (τ i) p.δ b) (hχ : b.χ = cutoff p.δ) :
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i)
        (p.V i) (p.G i) (I i) (Z i) p.J (p.O i) p.n₀ (A i) (W i) (X i) b u w := by
    have c := hc₀ b fit
    have hm := (ht i).apply (hA i) H g hg hN hq ⟨S,hc⟩ (hf i) p.width fit c.toCell
    obtain ⟨hu,hv⟩ := bounds i fit hχ c.energy.top (hm.slices (by omega))
    refine ⟨c,hm,hu,hv,fun l => ?_⟩
    obtain ⟨ψ,hψ,hv,hi⟩ := c.full hχ n hn _ (hA i) l _ (hm.edge (by omega) p.δ)
    exact ⟨ψ,hψ,hv,hi hm.interior⟩
  exact ⟨w,hg,t,g,hs,hw,hr,result _ (box_fits H.time.pos _ p.label) rfl,result⟩

theorem higher (h : p.realized) : p.all_orders := p.higher_for Localized h

theorem high_from_data : ∃ p : Setup, p.all_orders := by
  obtain ⟨p,h⟩ := choose_setup
  exact ⟨p,p.higher h⟩

end OrderChoice.Setup

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.higher_for
