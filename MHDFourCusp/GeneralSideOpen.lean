import MHDFourCusp.GeneralSideCuts
import MHDFourCusp.TiltedCollarOpen

/-!
# Smoothness on both sides of an outer wall in a general spectral ball
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel entranceClock torusProfile torusProfile_smooth entranceClock_smooth
  entranceClock_zero torusProfile_bound uniformClockCost)
open PressureRows (Chart Eigen Args Axis D db dy)
open PressureEnergy (Space Box event)
open FullBoundary (Problem Development Greatest)
open FullCover (Angles Slope)
open Cartesian (time spaceProj)
open scoped ContDiff
variable {q f : Chart} {e : Eigen} {U : State} {x : Point} {y : Space} {N m : ℕ}
    {K : Set Args} {A B C Y R s t₀ κ ε : ℝ}

theorem open_in_ball
    (spec : ∀ v ∈ Metric.closedBall (U,0) κ,
      e.Regular v ∧ ContDiffAt ℝ ∞ e.speed v ∧ ContDiffAt ℝ ∞ e.vector v)
    (row : q.e = e.scaled ε)
    (smooth : Smooth q x) (room : dist (q.args x) (U,0) < κ)
    (field : ∀ᶠ p in 𝓝 (q.graph x), ContDiffAt ℝ ∞ q.u p) :
    ∀ᶠ z in 𝓝 x, Smooth q z := by
  have near := (smooth.valid.args_D 0).diff.continuousAt.tendsto.eventually
    (Metric.ball_mem_nhds (q.args x) (sub_pos.mpr room))
  have along := smooth.valid.graph_smooth.continuousAt.tendsto.eventually field
  filter_upwards [smooth.valid_germ,near,along] with z valid hz hu
  have hdist := Metric.mem_ball.mp hz
  have mem : q.args z ∈ Metric.closedBall (U,0) κ := Metric.mem_closedBall.mpr
    ((dist_triangle _ (q.args x) _).trans (lt_sub_iff_add_lt.mp hdist).le)
  obtain ⟨_,speed,vector⟩ := spec _ mem
  refine ⟨valid,hu,graph_inherits_smoothness valid hu,?_,?_⟩
  · rw [row]
    exact speed
  · rw [row]
    exact contDiffAt_const.smul vector

theorem open_wall_in_ball (U : State) (e : Eigen) (hκ : 0 < κ)
    (spec : ∀ v ∈ Metric.closedBall (U,0) κ,
      e.Regular v ∧ ContDiffAt ℝ ∞ e.speed v ∧ ContDiffAt ℝ ∞ e.vector v)
    (C Y : ℝ) (hY : 0 ≤ Y) (hm : 1 ≤ m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q f : Chart} {t₀ s A d : ℝ} {y : Space} {w : Slope} (z : Angles),
      let F := entranceClock t₀ ε (torusProfile z d w)
      ε*d ≤ 1/12 → ‖w‖ ≤ d → s ∈ Ioc 0 (2*ε^50) →
      q.e = e.scaled ε → q.e = f.e → q.u = f.u →
      q.Φ (atLabel t₀ y) = f.Φ (atLabel t₀ y) →
      dist (q.args (atLabel t₀ y)) (U,0) ≤ κ/2 →
      Interior u f.u t₀ (ε^8/4) (6*ε^50) ε A (2*m+1) (foot f t₀ y) →
      OnCuts f y m t₀ ε C Y →
      (∀ r ∈ Icc 0 s, Smooth q (F (atLabel r y))) →
      ∀ᶠ p in 𝓝 (atLabel s y), Smooth q (F p) := by
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), Y*(2*ε^50)+κ/2 < κ :=
    (show ContinuousAt (fun x : ℝ => Y*(2*x^50)+κ/2) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_lt_self hκ)
  have short : ∀ᶠ ε in 𝓝 (0:ℝ), C*ε^33 < 1/4 :=
    (show ContinuousAt (fun x : ℝ => C*x^33) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds small,
    eventually_nhdsWithin_of_eventually_nhds short] with ε he hs₁ hs₂
  change 0 < ε at he
  intro P u q f t₀ s A d y w z F fee hw hs row eq field start close disk cuts reg
  have hF : ContDiff ℝ ∞ F := entranceClock_smooth t₀ ε (torusProfile_smooth z d w)
  have test (r : ℝ) (hr : r ∈ Icc 0 s) :=
    cuts z d w fee hw r ⟨hr.1,hr.2.trans hs.2⟩ q eq field start
      (fun l hl => reg l (Icc_subset_Icc_right hr.2 hl))
  have drift := pulled_args_move (F := F) (q := q) (y := y) hs.1.le Y
    (fun r hr => (reg r hr).packed.comp _ hF.contDiffAt)
    (fun r hr => ((test r hr).2 [none] (by decide) hm).1)
  have init : F (atLabel 0 y) = atLabel t₀ y := entranceClock_zero _ _ _ _
  rw [init] at drift
  have room : dist (q.args (F (atLabel s y))) (U,0) < κ :=
    (dist_triangle _ (q.args (atLabel t₀ y)) _).trans_lt
      ((add_le_add (drift.trans (mul_le_mul_of_nonneg_left hs.2 hY)) close).trans_lt hs₁)
  have motion : C*ε^41 < ε^8/4 := by
    have val := mul_lt_mul_of_pos_right hs₂ (pow_pos he 8)
    rw [mul_assoc,← pow_add,show (33:ℕ)+8 = 41 by decide] at val
    exact val.trans_eq (by ring)
  have move := (test s (right_mem_Icc.mpr hs.1.le)).1.trans_lt motion
  have chart := reg s (right_mem_Icc.mpr hs.1.le)
  apply hF.continuous.continuousAt.tendsto.eventually
  apply open_in_ball spec row chart room
  obtain ⟨t,ht,hit⟩ := clock_inside z he fee hw hs t₀ y
  change F (atLabel s y) = atLabel t y at hit
  change |q.Φ (F (atLabel s y))-f.Φ (atLabel t₀ y)| < ε^8/4 at move
  rw [hit] at move ⊢
  exact disk.around_ray field ht move

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.open_in_ball
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.open_wall_in_ball
