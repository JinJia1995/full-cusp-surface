import MHDFourCusp.TiltedRestart27Cap

/-!
# A common interior gap for moving contact times

Take the limit along the very filter used for all physical jets.
A point belonging to an extension above the plane roof then has a
full physical ball and a positive time gap working simultaneously
for the approximations in the filter. The ball is a Cartesian ball,
not a ball in the coordinates of any one approximation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary Regional RegularCost
open FullAtlas (Y)
open Cauchy (Admissible)
open PressureEnergy (Point)
open scoped ContDiff

variable {R : ℝ → ℝ} {t₀ E X w : ℝ} {S : ℕ → Y 2 → ℝ}

theorem clock_limit (bounds : ∀ i y, S i y ∈ Icc (t₀+E/2) (t₀+2*E))
    (per : ∀ i (j : Fin 2), Function.Periodic (S i) (Pi.single j (2*Real.pi)))
    (slope : ∀ i y z, S i y-S i z ≤ 9/16*dist y z) :
    (∀ y, value S y ∈ Icc (t₀+E/2) (t₀+2*E) ∧
      Tendsto (fun i => S i y) along (𝓝 (value S y))) ∧
    (∀ j : Fin 2, Function.Periodic (value S) (Pi.single j (2*Real.pi))) ∧
    ∀ y z, value S y - value S z ≤ 9/16*dist y z := by
  have lim (y) := chosen S y isCompact_Icc (Eventually.of_forall (fun i => bounds i y))
  refine ⟨lim,?_,?_⟩
  · intro j y
    exact congrArg (limUnder along) (funext fun i => per i j y)
  intro y z
  exact le_of_tendsto ((lim y).2.sub (lim z).2) (Eventually.of_forall fun i => slope i y z)

theorem clock_room (bounds : ∀ i y, S i y ∈ Icc (t₀+E/2) (t₀+2*E))
    (slope : ∀ i y z, S i y-S i z ≤ 9/16*dist y z)
    {z : Point} (fresh : clock z < value S (FullAtlas.transverse z)) :
    ∃ δ > 0, ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ,
      clock p + δ < S i (FullAtlas.transverse p) := by
  let y := FullAtlas.transverse z
  let δ := (value S y - clock z)/4
  have hd : 0 < δ := div_pos (sub_pos.mpr fresh) (by norm_num)
  have lim := (chosen S y isCompact_Icc (Eventually.of_forall fun i => bounds i y)).2
  refine ⟨δ,hd,?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (show clock z+3*δ < value S y by
    change clock z < value S y at fresh
    unfold δ
    linarith only [fresh]))] with i hi
  intro p hp
  have hd' := Metric.mem_ball.mp hp
  have hs := lift_slope (by norm_num : (0:ℝ) ≤ 9/16) (slope i) z p
  rw [dist_comm z p] at hs
  have ht : clock p-clock z ≤ dist p z := by
    refine (le_abs_self _).trans ?_
    rw [← Real.dist_eq]
    exact dist_le_pi_dist p z none
  change clock z+3*δ < S i (FullAtlas.transverse z) at hi
  linarith only [hs,ht,hd',hi,hd]

theorem cap_room
    (base : PlaneFlow.Slope R) (plateau : ∀ x, |x-X| ≤ 16*w → R x = t₀+E/2)
    (he : 0 < E) (room : 4*E ≤ w)
    (bounds : ∀ i y, S i y ∈ Icc (t₀+E/2) (t₀+2*E))
    (slope : ∀ i y z, S i y-S i z ≤ 9/16*dist y z)
    {z : Point} (old : R (axis z) ≤ clock z)
    (fresh : z ∈ Cauchy.under (cap R (value S) t₀ E X w)) :
    ∃ δ > 0, ∀ᶠ i in along, ∀ p ∈ Metric.ball z δ,
      |axis p-X| < 16*w ∧ t₀ < clock p ∧ clock p+δ < S i (FullAtlas.transverse p) := by
  have upper (y) := (chosen S y isCompact_Icc (Eventually.of_forall fun i => bounds i y)).1.2
  obtain ⟨near,past,pre,_⟩ := cap_extension base plateau he room upper
    (y := FullAtlas.transverse z) old fresh.2
  obtain ⟨δ,hd,gap⟩ := clock_room bounds slope pre
  have nb : ∀ᶠ p in 𝓝 z, |axis p-X| < 16*w ∧ t₀ < clock p :=
    ((axis.continuous.continuousAt.sub continuousAt_const).abs.eventually_lt
      continuousAt_const near).and (continuousAt_const.eventually_lt
        clock.continuous.continuousAt past)
  obtain ⟨ρ,hρ,can⟩ := Metric.mem_nhds_iff.mp nb
  refine ⟨min ρ δ,lt_min hρ hd,?_⟩
  filter_upwards [gap] with i hi
  intro p hp
  obtain ⟨hn,ho⟩ := can (Metric.ball_subset_ball (min_le_left ρ δ) hp)
  exact ⟨hn,ho,(add_le_add le_rfl (min_le_right ρ δ)).trans_lt
    (hi p (Metric.ball_subset_ball (min_le_right ρ δ) hp))⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.clock_limit
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.cap_room
