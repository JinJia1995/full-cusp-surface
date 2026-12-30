import MHDFourCusp.GeneralCompareJets

/-!
# Common damping coefficient for all commuted orders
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
variable {N P k j n : ℕ} {β ε θ r B L c A C : ℝ} {K : Set State}
  {φ : ℝ → State} {d : PlaneBounds} {R G T : ℝ → ℝ} {τ : Family → ℝ}
  {U V W : Field} {z : Point} {w : PlaneRays.Profile}

theorem collect (hb : CurrentBounds K c C)
    (ht : Tame K N (planePower N) L A)
    (ha : 0 < A) (he : 0 < ε) (he' : ε ≤ 1) (hl : ε^2+L*ε ≤ r) (hB : 0 < B)
    (hk : Metric.closedBall (background β) r ⊆ K)
    (g : General.Reference N n β φ ε B L d τ G T w)
    (hr : Interior ε G R) (b : Higher N ε R θ U (planeLift w)) :
    Collection K R (majorant ε (B+1) τ) θ C (A*(1+N))
      (ε^(losses N*N*2)) U (raw N (U-planeLift w)) (scaled N (losses N) ε (U-planeLift w)) := by
  have d := neighbors g hr hl hk b.toBootstrap
  have smooth (s) (hs : s ∈ Icc 0 θ) (y) (hy : y ∈ cylinder) :
      ContDiffAt ℝ ∞ (U-planeLift w) (push R (event s y)) :=
    (b.regular s hs y hy).sub (lift_smooth g hr b.time s hs y hy)
  refine ⟨b.time,hr.toRegion,majorant_continuous he _ _,
    fun t => (majorant_pos he (by positivity) τ t).le,d.perturbed,?_,?_,?_,
    by positivity,by positivity,scaled_below he he' _ _ _,scaled_above he he' _ _ _,?_⟩
  · exact fun i t h₁ y h₂ => (spaceJet_smooth i.2 (smooth t h₁ y h₂)).of_le (by decide)
  · intro i t h₁ y h₂
    have hh := (spaceJet_smooth i.2 (smooth t h₁ y h₂)).of_le
      (show (1:WithTop ℕ∞) ≤ ∞ by decide)
    exact contDiffAt_const.smul hh
  · intro i j z
    exact congrArg (fun v : State => (ε^(losses N*i.1.val)) • v)
      (((b.periods.sub (plane_periodic w)).spaceJet i.2) j z)
  · intro t h₁ y h₂
    apply controlled hb ht ha (fun k hj => jet_input g hr hl hk b hj t h₁ y h₂)
    exact le_trans (le_mul_of_one_le_left he.le (by linarith only [hB] : 1 ≤ B + 1))
      (majorant_base he (by positivity) τ _)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.collect
