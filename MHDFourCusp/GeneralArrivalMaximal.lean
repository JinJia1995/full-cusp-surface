import MHDFourCusp.GeneralArrivalRegular

/-!
# The physical limit on the greatest development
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
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

/-- The whole strip has a single physical solution. Convergence of the
Cartesian words is recorded on that same solution, for use at an interior face. -/
structure Classical (k q : ℕ) (ε β : ℝ) (φ : ℝ → State) (ξ : Space → State)
    (ρ : ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile) {W : Set State}
    (d : Development (Cauchy.problem W (cauchyDatum β φ ε ξ))) : Prop where
  greatest : Greatest d
  union : d.dom = unionDom (Cauchy.problem W (cauchyDatum β φ ε ξ))
  physical : Slab.Physical d
  inside : lowerDomain G ε ⊆ d.dom
  range : ∀ z ∈ lowerDomain G ε, d.sol z ∈ Metric.closedBall (background β) (ρ/2) ∧ d.sol z ∈ zone
  smooth : ∀ z ∈ lowerDomain G ε, 0 < clock z → ContDiffAt ℝ k d.sol z
  comparison : ∀ z ∈ lowerDomain G ε, 0 < clock z →
    ∀ j ≤ k, ∀ α : Word j, ‖spaceJet α (d.sol-planeLift U) z‖ ≤ ε^q/2

theorem maximal_limit (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) (ρ/2) G U (u i)) (hL : 0 ≤ L)
    (hN : 5 ≤ N) (hk : k+4 ≤ N) (hβ : β ∈ fields)
    (hG : Continuous G) (ad : Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x))
    (hρ : 0 < ρ) (safe : Slab.Safe ρ)
    (init : ∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z)))
    (div : ∀ x, Divergence.datumDiv (MaterialPath.datum (cauchyDatum β φ ε ξ)) x = 0)
    (W : Set State) (op : IsOpen W) (press : W ⊆ Ω) (sub : Metric.ball (background β) ρ ⊆ W) :
    ∃ v : Development (Cauchy.problem W (cauchyDatum β φ ε ξ)),
      Classical k q ε β φ ξ ρ G U v ∧
      ∀ z ∈ lowerDomain G ε, Tendsto (fun i => (u i).sol z) along (𝓝 (v.sol z)) ∧
        (0 < clock z → ∀ α : PressureWord.Word, α.length ≤ k →
          Tendsto (fun i => PressureWord.jet α (u i).sol z) along (𝓝 (PressureWord.jet α v.sol z))) := by
  have hood := (safe.cone hβ).1
  obtain ⟨ok,lim⟩ := regular_limit ref arr hL hN hG ad (half_lt_self hρ) hood.pressure init
  let piece := Slab.enlarge sub (ok.development hood ad)
  obtain ⟨v,hg,dom,_⟩ := Cauchy.maximal op press piece
  obtain ⟨incl,eq⟩ := hg piece
  have bound (z : Point) (hz : z ∈ lowerDomain G ε) :
      v.sol z ∈ Metric.closedBall (background β) (ρ/2) := by
    rw [eq hz]
    exact (lim z hz).1
  have limits (z : Point) (hz : z ∈ lowerDomain G ε) :
      Tendsto (fun i => (u i).sol z) along (𝓝 (v.sol z)) := by
    rw [eq hz]
    exact (lim z hz).2
  have high := high_limit ref arr hL
    ((Metric.closedBall_subset_ball (half_lt_self hρ)).trans hood.pressure) hG hk limits
  refine ⟨v,⟨hg,dom,MaterialPath.physical_C1 v press div,incl,?_,
    fun z hz ht => (high z hz ht).1,fun z hz ht => (high z hz ht).2.2⟩,?_⟩
  · exact fun z hz => ⟨bound z hz,safe β hβ
      (Metric.closedBall_subset_closedBall (half_lt_self hρ).le (bound z hz))⟩
  exact fun z hz => ⟨limits z hz,fun ht => (high z hz ht).2.1⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.maximal_limit
