import MHDFourCusp.GeneralSideSequence

/-!
# An open compatible ball admitting four physical families of pencils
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
open CartesianEnergy.FiniteLimit (lowerDomain along finite_sub)
open PressureWord (step)
open CartesianEnergy.Sobolev (H embed representative open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ} {S K : Set State}
variable {a : Family → ℝ} {d₀ : Family → Localization.Profile}
  {W₀ : PlaneRays.Profile} {i : Family} {z : Point}

open PressureWord.Top.Joint.EntryEnergy (FamilyBounds Measurements Realizes FourPencils)
open PressureWord.Top.Joint.Fiber (PencilBounds)
variable {w σ J B₁ J₁ w₁ δ : ℝ} {Z : Family → State} {m₀ k₀ n₀ : ℕ}
    {v₀ : FamilyBounds β}

def MeasuredBall (v₀ : FamilyBounds β) (t x : Family → ℝ) (n₀ N q : ℕ)
    (ε F : ℝ) (p P : ℕ) (φ : ℝ → State) (ρ : ℝ) (G : ℝ → ℝ) (W₀ : PlaneRays.Profile) : Prop :=
  IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
  ∀ X ∈ Metric.ball (0 : H N) (ε^P),
    let ξ := representative (embed N X)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∀ S : Set State, IsOpen S → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
      ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
        Classical (N-4) (mixedExponent N q) ε β φ ξ ρ G W₀ v ∧
        MixedClose (N-4) q ε G W₀ v.sol ∧
        WithPencils v₀ t x n₀ N q ε F p P φ ξ ρ G W₀ v

theorem EntranceBall.measure (low : Gate d β ε w₁ r σ B₁ J₁ t a x d₀ R U Z 13 14 717)
    (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (hk : 14 ≤ k₀) (hs : k₀+4 ≤ N) (hq : 717 ≤ q)
    (paid : Realizes v₀ δ B J ρ B₁ J₁ d m₀ k₀ q n₀ ε)
    (room : δ < σ/2)
    (ball : EntranceBall d w r σ B J t a x d₀ R U Z m₀ N q ε F p P β φ ρ G W₀) :
    MeasuredBall v₀ t x n₀ N q ε F p P φ ρ G W₀ := by
  refine ⟨ball.1,ball.2.1,?_⟩
  intro X hX
  obtain ⟨smooth,periods,solenoidal,use⟩ := ball.2.2 X hX
  refine ⟨smooth,periods,solenoidal,?_⟩
  intro S hS press wide
  obtain ⟨v,cl,close,_,appr⟩ := use S hS press wide
  exact ⟨v,cl,close,appr.pencils low plane hk hs hq paid room press wide⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.EntranceBall.measure
