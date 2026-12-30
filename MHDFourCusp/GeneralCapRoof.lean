import MHDFourCusp.GeneralCapColumns

/-!
# Coverage up to the limiting clocks on open vertical columns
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
variable {ρ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
    {u : ∀ i, Development (Cauchy.problem S (g₁ i))}
    {v : Development (Cauchy.problem S g₀)} {W₀ : Cauchy.Height}
open FullAtlas (event)
open FullCover (Angles)
open PressureRows (Chart label)
open PressureWord.Top.Joint.Fiber (Budget ContactGraph impact_at_angle)
open CartesianEnergy.FiniteLimit (cap_small cap_admissible cap_room cap_center cap clock_limit chosen)
variable {t₀ X w κ a₀ b₀ W₁ : ℝ} {q₀ : Chart} {S₀ : Angles → ℝ} {Y₀ : Angles → Point}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point}
variable {A₁ X₁ : ℕ → Angles → ℝ} {T₁ Z₁ : Angles → ℝ}

theorem CapBase.columns (h : CapBase u β ε ρ G v) (geom : MovingGeometry t₀ ε X A₁ X₁)
    (core : CoreEstimates u β ρ t₀ r A₁ X₁)
    (base : PlaneFlow.Slope (lowered G (ε^50/2)))
    (adm : Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x))
    (flat : ∀ y, |y-X| ≤ r → G y = t₀+ε^50)
    (pos : 0 < ε) (hw : 0 < w) (large : 4*ε^50 ≤ w)
    (tiny : 4*ε^24 ≤ w) (inside : 16*w+ε^24 < r) :
    Columns u β ρ v t₀ ε X w A₁ X₁ (value A₁) (value X₁) := by
  obtain ⟨limits,periodic,lipschitz⟩ := clock_limit geom.bounds geom.periodic geom.slope
  let R := lowered G (ε^50/2)
  have plateau (x : ℝ) (near : |x-X| ≤ 16*w) : R x = t₀+ε^50/2 := by
    have live := flat x (near.trans (by linarith only [inside,show 0 ≤ ε^24 from by positivity]))
    change G x - ε^50/2 = _
    rw [live]
    ring
  have good := cap_admissible adm periodic lipschitz t₀ (ε^50) X w
  have sol := h.include_under good (by
    intro z hz late
    obtain ⟨δ,hδ,ready⟩ := cap_room base plateau (pow_pos pos 50) large
      geom.bounds geom.slope late hz
    obtain ⟨H,hH,words⟩ := core δ hδ
    refine ⟨δ,hδ,H,hH,?_⟩
    filter_upwards [ready] with j hj y hy
    obtain ⟨close,above,below⟩ := hj y hy
    let θ := FullAtlas.transverse y
    have near : |axis y - X₁ j θ| < r := by
      apply (abs_sub_le _ X _).trans_lt
      rw [abs_sub_comm X]
      exact (add_le_add close.le (geom.place j θ)).trans_lt inside
    have e := words j θ (clock y) (axis y) above below near
    have idx : event (clock y) (axis y) θ = y := FullAtlas.event_coordinates y
    dsimp only at e
    rwa [idx] at e)
  have ylimit (z : Angles) := chosen X₁ z (isCompact_closedBall X (ε^24))
    (Eventually.of_forall fun j => Metric.mem_closedBall.mpr
      (by rw [Real.dist_eq]; exact geom.place j z))
  have fixed (z : Angles) : |value X₁ z-X| ≤ ε^24 := by
    rw [← Real.dist_eq]
    exact Metric.mem_closedBall.mp (ylimit z).1
  refine ⟨periodic,lipschitz,hw,fun z => (limits z).1,fun z => (limits z).2,
    fixed,fun z => (ylimit z).2,?_⟩
  intro z y near t ht
  have xy : |y-X| ≤ w := by
    apply (abs_sub_le _ (value X₁ z) _).trans
    linarith only [fixed z,near,tiny,hw]
  have ceiling := cap_center plateau hw (fun θ => (limits θ).1.1) (fun θ => (limits θ).1.2) xy z
  refine ⟨_,good,?_,sol⟩
  simp only [Cauchy.under,mem_setOf_eq,Cauchy.top,FullAtlas.time_event,
    FullAtlas.long_event,FullAtlas.transverse_event]
  rw [ceiling]
  exact ht

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CapBase.columns
