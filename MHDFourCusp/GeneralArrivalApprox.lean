import MHDFourCusp.GeneralSlabBall
import MHDFourCusp.TiltedRestart27Tail
import MHDFourCusp.GeneralArrivalFamily

/-!
# Approximating every point of the open ball by localized solenoidal data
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
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

theorem approximate {X : H N} (hN : 3 ≤ N) (hp : 0 < ε)
    (hX : X ∈ Metric.ball (0 : H N) (ε^P)) :
    let ξ := representative (embed N X)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∃ η : ℕ → Space → State, (∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z))) ∧
      ∀ j, Localized (η j) ∧ SmallData N P ε (η j) ∧ (∀ z, Divergence.datumDiv (η j) z = 0) := by
  intro ξ
  obtain ⟨weak,zero,small,reg,per,div,_⟩ := ball_data hN hp hX
  let f := fun j => regularize j (embed N X)
  have get (j : ℕ) :
      ∃ g, Localized g ∧ SmallData N P ε g ∧ (∀ z, Divergence.datumDiv g z = 0) ∧
        ∀ z, |z 0| ≤ (j : ℝ) → g z = f j z := by
    obtain ⟨g,loc,mass,hd,eq,_⟩ := Solenoidal.trim_strict (regular_smooth j (embed N X))
      (regular_periods j _) (weak.divergence (by omega) zero j) (weak.data j).1
      ((weak.data j).2.trans_lt small) (j : ℝ) zero_lt_one
    exact ⟨g,loc,mass,hd,eq⟩
  choose η hη using get
  refine ⟨reg,per,div,η,?_,fun j => ⟨(hη j).1,(hη j).2.1,(hη j).2.2.1⟩⟩
  intro z
  have lim : Tendsto (fun j => f j z) atTop (𝓝 (ξ z)) :=
    (weak.uniform (α := []) (by simp; omega)).tendsto_at z
  refine lim.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |z 0|)]
    with j hj
  exact ((hη j).2.2.2 z hj).symm

theorem lowered_admissible (env : Envelope t x l r A G) (hl : ε^50 < l) :
    Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x) := by
  have nonneg : 0 ≤ ε^50 := by positivity
  refine ⟨fun y _ => sub_pos.mpr ((half_le_self nonneg).trans_lt
    (hl.trans_le (env.graph.bounds y).1)),?_,?_⟩
  · intro i z
    exact congrArg (fun p : PlaneFlow.Point => lowered G (ε^50/2) p.2) (planeProj_shift i z)
  intro z w
  have hx : |axis z - axis w| ≤ dist z w := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist z w (some 0)
  change (G (axis z)-ε^50/2)-(G (axis w)-ε^50/2) ≤ _
  rw [sub_sub_sub_cancel_right]
  exact (env.graph.slope _ _).trans (by linarith only [hx,dist_nonneg (x := z) (y := w)])

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.approximate
#print axioms MHDFourCusp.MHD.General.Comparison.lowered_admissible
