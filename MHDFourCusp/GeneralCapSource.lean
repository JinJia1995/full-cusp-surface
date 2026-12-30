import MHDFourCusp.GeneralCapDomain

/-!
# Extension criteria from the actual physical approximation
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
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

open FullBoundary (Problem Development Greatest)
open CartesianEnergy.FiniteLimit (along value lowerDomain)

variable {ρ : ℝ} {S : Set State} {η : ℕ → Space → State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
  {v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}
open CartesianEnergy.FiniteLimit (local_limit)
variable {W₀ : MHDFourCusp.Cauchy.Height}

theorem cap_base (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) (ρ/2) G U (u i))
    (cl : Classical k q ε β φ ξ ρ G U v)
    (hL : 0 ≤ L) (hN : 15 ≤ N) (hβ : β ∈ fields)
    (hG : Continuous G) (ad : Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x))
    (hρ : 0 < ρ) (safe : Slab.Safe ρ)
    (init : ∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z)))
    (wide : Metric.ball (background β) ρ ⊆ S) :
    CapBase u β ε ρ G v := by
  have hood := (safe.cone hβ).1
  obtain ⟨ok,lim⟩ := regular_limit ref arr hL (by omega) hG ad (half_lt_self hρ) hood.pressure init
  refine ⟨hood,wide,hρ,cl.greatest,cl.physical,fun x => ad.positive x 0,ok,
    fun z hz => ⟨fun i => (arr i).inside hz,lim z hz⟩,?_⟩
  exact fun _ hz ht => before_patch ref arr hL
    ((Metric.closedBall_subset_ball (half_lt_self hρ)).trans hood.pressure) hN hG ht hz.2

theorem CapBase.reached (a : CapBase u β ε ρ G v)
    (ad : Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x)) :
    ∀ z ∈ lowerDomain G ε, Reached u β ρ v z :=
  a.include_under ad (fun _ hz late => (not_lt.mpr late hz.2).elim)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.cap_base
#print axioms MHDFourCusp.MHD.General.Comparison.CapBase.reached
