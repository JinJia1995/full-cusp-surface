import MHDFourCusp.GeneralEntranceGate

/-!
# An open Hilbert ball with four physical pressure charts and a common approximation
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
variable {a : Family → ℝ} {d₀ : Family → Localization.Profile}
  {W₀ : PlaneRays.Profile} {i : Family} {z : Point}

variable {w σ J L₀ : ℝ} {Z : Family → State} {m₀ : ℕ}


def WithCharts (d : PlaneBounds) (w r σ B J : ℝ) (t a x : Family → ℝ)
    (d₀ : Family → Localization.Profile) (R : ℝ → ℝ) (U : PlaneRays.Profile) (Z : Family → State)
    (m₀ N q : ℕ) (ε F : ℝ) (p P : ℕ) (β : ℝ) (φ : ℝ → State) (ξ : Space → State)
    (ρ : ℝ) (G : ℝ → ℝ) (W₀ : PlaneRays.Profile)
    (v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))) : Prop :=
  ∃ η : ℕ → Space → State, (∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z))) ∧
    (∀ j, Localized (η j) ∧ SmallData N P ε (η j) ∧ (∀ z, Divergence.datumDiv (η j) z = 0)) ∧
    ∃ u : ∀ j, Development (Cauchy.problem S (cauchyDatum β φ ε (η j))),
      (∀ j, Arrival N (mixedExponent N q) ε F p β φ (η j) (ρ/2) G W₀ (u j) ∧
        MixedClose (N-4) q ε G W₀ (u j).sol ∧
        FourAccess d β ε w r σ B J t a x d₀ R U Z m₀ (N-4) q (u j)) ∧
      ∀ z ∈ lowerDomain G ε, Tendsto (fun j => (u j).sol z) along (𝓝 (v.sol z)) ∧
        (0 < clock z → ∀ α : PressureWord.Word, α.length ≤ N-4 →
          Tendsto (fun j => PressureWord.jet α (u j).sol z) along (𝓝 (PressureWord.jet α v.sol z)))

def EntranceBall (d : PlaneBounds) (w r σ B J : ℝ) (t a x : Family → ℝ)
    (d₀ : Family → Localization.Profile) (R : ℝ → ℝ) (U : PlaneRays.Profile) (Z : Family → State)
    (m₀ N q : ℕ) (ε F : ℝ) (p P : ℕ) (β : ℝ) (φ : ℝ → State)
    (ρ : ℝ) (G : ℝ → ℝ) (W₀ : PlaneRays.Profile) : Prop :=
  IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
  ∀ X ∈ Metric.ball (0 : H N) (ε^P),
    let ξ := representative (embed N X)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∀ S : Set State, IsOpen S → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
      ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
        Classical (N-4) (mixedExponent N q) ε β φ ξ ρ G W₀ v ∧
        MixedClose (N-4) q ε G W₀ v.sol ∧
        FourAccess d β ε w r σ B J t a x d₀ R U Z m₀ (N-4) q v ∧
        WithCharts d w r σ B J t a x d₀ R U Z m₀ N q ε F p P β φ ξ ρ G W₀ v


theorem Gate.ball (h : Gate d β ε w r σ B J t a x d₀ R U Z m₀ (N-4) q)
    (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (ref : General.Reference N n β φ ε L₀ L d t G T W₀)
    (ball : MixedBall N q ε F p P β φ ρ G W₀) :
    EntranceBall d w r σ B J t a x d₀ R U Z m₀ N q ε F p P β φ ρ G W₀ := by
  refine ⟨ball.1,ball.2.1,?_⟩
  intro X hX ξ
  obtain ⟨sm,loop,mag,run⟩ := ball.2.2 X hX
  refine ⟨sm,loop,mag,?_⟩
  intro S op pos sub
  obtain ⟨v,sol,close,η,initial,good,u,seq,lim⟩ := run S op pos sub
  refine ⟨v,sol,close,h.access plane ref sol.physical sol.inside sol.smooth close,
    η,initial,good,u,?_,lim⟩
  intro j
  obtain ⟨live,comp⟩ := seq j
  exact ⟨live,comp,h.access plane ref live.physical live.inside
    (fun z hz ht => (live.smooth z hz ht).of_le (WithTop.coe_le_coe.mpr le_top)) comp⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Gate.ball
