import MHDFourCusp.GeneralCapSource
import MHDFourCusp.TiltedRestart27Columns

/-!
# Contact times in a flat portion of a general lower roof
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

theorem impact_within {g : Cauchy.Datum} {d : Development (Cauchy.problem S g)}
    (inside : lowerDomain T ε ⊆ d.dom)
    (hp : 0 < t₀) (room : ε^24 ≤ W₁*ε^6)
    (plateau : ∀ y, |y-X| ≤ W₁*ε^6 → T y = t₀+ε^50)
    (place : ∀ z, |PressureRows.label (Y₀ z)-X| ≤ ε^24)
    (hκ : 0 < κ) (small : κ ≤ 1/12) (short : ε^50 ≤ 1/2)
    (ha : 0 < a₀) (hb : b₀ ≤ 2*ε^50)
    (graph : ContactGraph d q₀ t₀ κ a₀ b₀ S₀ Y₀) :
    (∀ z, t₀+S₀ z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50)) ∧
    (∀ j : Fin 2, Function.Periodic (fun y => t₀+S₀ y) (Pi.single j (2*Real.pi))) ∧
    ∀ y z, (t₀+S₀ y)-(t₀+S₀ z) ≤ 9/16*dist y z := by
  refine ⟨?_,graph.absolute_periodic,?_⟩
  · intro z
    obtain ⟨lo,hi⟩ := graph.bounds z
    refine ⟨?_,add_le_add le_rfl (hi.trans hb)⟩
    apply le_of_not_gt
    intro h
    have no := (impact_at_angle (fun _ => rfl) (graph.touch z)).2
    apply no
    apply inside
    change 0 ≤ Cartesian.time 2 (event _ _ _) ∧
      Cartesian.time 2 (event _ _ _) < T (Cartesian.longitudinal 2 (event _ _ _)) - ε^50/2
    rw [FullAtlas.time_event,FullAtlas.long_event,plateau (Cartesian.longitudinal 2 (Y₀ z)) ((place z).trans room)]
    exact ⟨(add_pos hp (ha.trans_le lo)).le,by linarith only [h]⟩
  intro y z
  have bound : 4*κ*b₀ ≤ 9/16 := by
    have hh := mul_le_mul_of_nonneg_left (show b₀ ≤ 1 by linarith only [short,hb])
      (show 0 ≤ 4*κ by positivity)
    linarith only [small,hh]
  rw [add_sub_add_left_eq_sub,dist_eq_norm]
  exact (le_abs_self _).trans
    ((graph.slope y z).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _)))

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.impact_within
