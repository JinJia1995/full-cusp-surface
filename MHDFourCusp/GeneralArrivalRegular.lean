import MHDFourCusp.GeneralArrivalLimit
import MHDFourCusp.GeneralArrivalApprox

/-!
# Closed trace, field equations and periodicity of the finite regularity limit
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

theorem regular_limit (ref : General.Reference N n β φ ε B L d τ G T U)
    (arr : ∀ i, Arrival N q ε F p β φ (η i) c G U (u i)) (hL : 0 ≤ L) (hN : 5 ≤ N)
    (hG : Continuous G) (ad : Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x))
    (hρ : c < ρ) (safe : Metric.ball (background β) ρ ⊆ Ω)
    (init : ∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z))) :
    let f := fun i => (u i).sol
    Cauchy.Regular (Metric.ball (background β) ρ) (cauchyDatum β φ ε ξ)
      (fun x _ => lowered G (ε^50/2) x) (value f) ∧
    ∀ z ∈ lowerDomain G ε, value f z ∈ Metric.closedBall (background β) c ∧
      Tendsto (fun i => f i z) along (𝓝 (value f z)) := by
  intro f
  have sub : Metric.closedBall (background β) c ⊆ Metric.ball (background β) ρ :=
    Metric.closedBall_subset_ball hρ
  have lim := trace_limit ref arr hL (sub.trans safe) hN hG
  have range (z) (hz : z ∈ lowerDomain G ε) : value f z ∈ Metric.closedBall (background β) c :=
    Metric.isClosed_closedBall.mem_of_tendsto (lim z hz).2.1
      (Eventually.of_forall fun i => (arr i).range _ hz)
  refine ⟨⟨fun z hz => sub (range z hz),?_,?_,fun z hz => (lim z hz).1,?_⟩,
    fun z hz => ⟨range z hz,(lim z hz).2.1⟩⟩
  · intro x y
    have pin : FullAtlas.event 0 x y ∈ lowerDomain G ε := by
      change 0 ≤ Cartesian.time 2 _ ∧ Cartesian.time 2 _ < lowered G (ε^50/2) (Cartesian.longitudinal 2 _)
      simp only [FullAtlas.time_event,FullAtlas.long_event,le_refl,true_and]
      exact ad.positive x y
    let z := Cartesian.joinSpace 2 (x,y)
    have base := (tendsto_const_nhds (x := data β φ ε (z 0))).add ((init z).mono_left finer)
    refine tendsto_nhds_unique (lim _ pin).2.1 (base.congr' ?_)
    refine Eventually.of_forall fun i => ?_
    exact ((u i).trace _ (FullAtlas.time_event (0:ℝ) x y) |>.trans
      (Cauchy.initial_value _ _ _ _)).symm
  · intro i z hz
    exact congrArg (limUnder along)
      (funext fun j => (u j).shift i z ((arr j).inside hz))
  intro z hz ht
  have press := safe (sub (range z hz))
  exact (equations_iff press _ _).mp (FiniteLimit.equation (f := f) (u := value f) press
    (lim z hz).2.1 ((lim z hz).2.2 ht) (fun i => (u i).solves _ ((arr i).inside hz) ht))

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.regular_limit
