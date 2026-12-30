import MHDFourCusp.GeneralSideFour

/-!
# The physical approximations with four measured pencils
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

def WithPencils (v₀ : FamilyBounds β) (t x : Family → ℝ) (n₀ N q : ℕ) (ε F : ℝ)
    (p P : ℕ) (φ : ℝ → State) (ξ : Space → State) (ρ : ℝ) (G : ℝ → ℝ) (W₀ : PlaneRays.Profile)
    (v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))) : Prop :=
  ∃ η : ℕ → Space → State, (∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z))) ∧
    (∀ j, Localized (η j) ∧ SmallData N P ε (η j) ∧ (∀ z, Divergence.datumDiv (η j) z = 0)) ∧
    ∃ u : ∀ j, Development (Cauchy.problem S (cauchyDatum β φ ε (η j))),
      (∀ j, Arrival N (mixedExponent N q) ε F p β φ (η j) (ρ/2) G W₀ (u j) ∧
        MixedClose (N-4) q ε G W₀ (u j).sol ∧ Nonempty (FourPencils (u j) v₀ ε t x n₀)) ∧
      ∀ z ∈ lowerDomain G ε, Tendsto (fun j => (u j).sol z) along (𝓝 (v.sol z)) ∧
        (0 < clock z → ∀ α : PressureWord.Word, α.length ≤ N-4 →
          Tendsto (fun j => PressureWord.jet α (u j).sol z) along (𝓝 (PressureWord.jet α v.sol z)))

theorem WithCharts.pencils (low : Gate d β ε w₁ r σ B₁ J₁ t a x d₀ R U Z 13 14 717)
    (plane : PlaneResult β φ ε ρ d d₀ t a x l R G U)
    (hk : 14 ≤ k₀) (hs : k₀+4 ≤ N) (hq : 717 ≤ q)
    (paid : Realizes v₀ δ B J ρ B₁ J₁ d m₀ k₀ q n₀ ε)
    (room : δ < σ/2) (press : S ⊆ Ω) (wide : Metric.ball (background β) ρ ⊆ S)
    {ξ : Space → State} {v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}
    (h : WithCharts d w r σ B J t a x d₀ R U Z m₀ N q ε F p P β φ ξ ρ G W₀ v) :
    WithPencils v₀ t x n₀ N q ε F p P φ ξ ρ G W₀ v := by
  obtain ⟨η,conv,data,u,appr,lim⟩ := h
  refine ⟨η,conv,data,u,?_,lim⟩
  intro j
  obtain ⟨arr,close,acc⟩ := appr j
  exact ⟨arr,close,paid room arr.greatest press wide
    (acc.sampled low plane arr hk hs hq)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.WithCharts.pencils
