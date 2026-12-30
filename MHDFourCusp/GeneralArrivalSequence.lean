import MHDFourCusp.GeneralArrivalMixed

/-!
# Localized smooth approximants and their physical limit in one prescribed neighborhood
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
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
open CartesianEnergy.FiniteLimit (lowerDomain along finite_sub)
open PressureWord (step)
open CartesianEnergy.Sobolev (H embed representative open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ} {S K : Set State}

/-- Approximation on the same state neighborhood, with quantitative
control on every member and termwise convergence of the actual derivatives. -/
def Approached (N q : ℕ) (ε F : ℝ) (p P : ℕ) (β : ℝ) (φ : ℝ → State) (ξ : Space → State)
    (ρ : ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile)
    (v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))) : Prop :=
  ∃ η : ℕ → Space → State, (∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z))) ∧
    (∀ j, Localized (η j) ∧ SmallData N P ε (η j) ∧ (∀ z, Divergence.datumDiv (η j) z = 0)) ∧
    ∃ u : ∀ j, Development (Cauchy.problem S (cauchyDatum β φ ε (η j))),
      (∀ j, Arrival N (mixedExponent N q) ε F p β φ (η j) (ρ/2) G U (u j) ∧
        MixedClose (N-4) q ε G U (u j).sol) ∧
      ∀ z ∈ lowerDomain G ε, Tendsto (fun j => (u j).sol z) along (𝓝 (v.sol z)) ∧
        (0 < clock z → ∀ α : PressureWord.Word, α.length ≤ N-4 →
          Tendsto (fun j => PressureWord.jet α (u j).sol z) along (𝓝 (PressureWord.jet α v.sol z)))

def MixedBall (N q : ℕ) (ε F : ℝ) (p P : ℕ) (β : ℝ) (φ : ℝ → State)
    (ρ : ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile) : Prop :=
  IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
  ∀ X ∈ Metric.ball (0 : H N) (ε^P),
    let ξ := representative (embed N X)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∀ S : Set State, IsOpen S → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
      ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
        Classical (N-4) (mixedExponent N q) ε β φ ξ ρ G U v ∧
        MixedClose (N-4) q ε G U v.sol ∧ Approached N q ε F p P β φ ξ ρ G U v

theorem Stable.mixed_ball (h : Stable N (mixedExponent N q) ε F p P β φ ρ G U)
    (ref : General.Reference N n β φ ε B L d τ G T U) (hL : 0 ≤ L) (hN : 5 ≤ N)
    (hβ : β ∈ fields) (hφ : PlaneProfile φ) (env : Envelope t x l r A G) (hl : ε^50 < l)
    (hρ : 0 < ρ) (safe : Slab.Safe ρ)
    (sub : Metric.closedBall (background β) (ρ/2) ⊆ K) (small : L*ε ≤ ρ/2)
    (bound : ErrorBound N q K L ε) :
    MixedBall N q ε F p P β φ ρ G U := by
  obtain ⟨op,zero,_⟩ := open_ball (N := N) (by omega) ref.amplitude.1 P
  refine ⟨op,zero,?_⟩
  intro X hX ξ
  obtain ⟨sm,loop,hd,η,initial,all⟩ := approximate (by omega) ref.amplitude.1 hX
  have le : (1 : WithTop ℕ∞) ≤ (↑(N-2) : WithTop ℕ∞) := by
    exact_mod_cast (show 1 ≤ N-2 by omega)
  have div := datum_div hφ β ε (sm.differentiable le) hd
  refine ⟨sm,loop,hd,?_⟩
  intro W op press cover
  choose u hu using fun j => h (η j) (all j).1 (all j).2.1 (all j).2.2
    W op press cover
  obtain ⟨v,hv,lim⟩ := maximal_limit (k := N-4) ref hu hL hN (by omega) hβ
    env.graph.smooth.continuous (lowered_admissible env hl) hρ safe initial div W op press cover
  have high := mixed_limit ref hu hN sub small bound hv.smooth (fun z hz => (lim z hz).2)
  refine ⟨v,hv,high,η,initial,all,u,?_,lim⟩
  intro j
  refine ⟨hu j,?_⟩
  intro z hz ht α ha
  have g := compared ref (hu j) (by omega : N-4+3 ≤ N) sub small hz ht
  rw [JetEstimate.jet_sub g.su g.sv]
  exact bound g α ha

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Stable.mixed_ball
