import MHDFourCusp.TiltedRestart27CapDomain
import MHDFourCusp.TiltedRestart27CoreWords

/-!
# Physical clocks and the flat part of the plane roof

A contact cannot be earlier than the common lower roof. The
obstruction here is membership in the domain of the actual solution
at the specified angle. A neighborhood of the limiting position fits
strictly inside the constant part of the admissible cap.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 6400
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open PressureRows (Chart label)
open PressureWord.Top.Joint.Fiber (Budget ContactGraph impact_at_angle)
open scoped ContDiff

variable {T : ℝ → ℝ} {ε D r B m L F c t₀ X W κ a₀ b₀ : ℝ} {n N p q : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : Space → State} {d : Development (perturbedProblem ε ξ)} {q₀ : Chart}
  {S : Angles → ℝ} {Y : Angles → Point}

theorem lower_base (h : Ready ε 1 D r C T U τ a x)
    (ref : Reference N ε B m L n T U τ x) :
    let R := lowered T (ε^50/2)
    PlaneFlow.Slope R ∧ Cauchy.Admissible (fun x _ => R x) := by
  intro R
  have hp := h.formation.endpoints.separation.positive
  have graph := ref.graphs _ ⟨le_rfl,(half_lt_self (pow_pos hp 50)).le⟩
  refine ⟨graph.slope,fun y _ => ?_,?_,?_⟩
  · exact (div_pos (div_pos Family.rightFast.τ_pos (by norm_num)) hp).trans_le (graph.lower y)
  · intro i z
    exact congrArg (fun p : PlaneFlow.Point => R p.2) (planeProj_shift i z)
  intro z u
  have hx : |axis z - axis u| ≤ dist z u := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist z u (some 0)
  exact (graph.slope (axis z) (axis u)).trans
    (by linarith only [hx,dist_nonneg (x := z) (y := u)])

theorem cap_small (hW : 0 < W) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, let w := W*ε^6/32
      0 < ε ∧ ε^50 ≤ 1/2 ∧ 4*ε^50 ≤ w ∧ 4*ε^24 ≤ w ∧ 16*w+ε^24 < W*ε^6 := by
  have shift : ∀ᶠ ε in 𝓝 (0:ℝ), 128*ε^18 < W :=
    (show ContinuousAt (fun x : ℝ => 128*x^18) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa)
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), ε^50 < 1/2 :=
    (show ContinuousAt (fun x : ℝ => x^50) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [cap_width hW,self_mem_nhdsWithin,shift.filter_mono nhdsWithin_le_nhds,
    tiny.filter_mono nhdsWithin_le_nhds] with ε fee he move small
  change 0 < ε at he
  exact ⟨he,small.le,fee.2.1,by linarith only [mul_lt_mul_of_pos_right move (pow_pos he 6)],fee.2.2⟩

theorem impact_geometry (arr : Arrival N q F p T U d)
    (hp : 0 < t₀) (room : ε^24 ≤ W*ε^6)
    (plateau : ∀ y, |y-X| ≤ W*ε^6 → T y = t₀+ε^50)
    (place : ∀ z, |label (Y z)-X| ≤ ε^24)
    (hκ : 0 < κ) (small : κ ≤ 1/12) (short : ε^50 ≤ 1/2)
    (ha : 0 < a₀) (hb : b₀ ≤ 2*ε^50)
    (graph : ContactGraph d q₀ t₀ κ a₀ b₀ S Y) :
    (∀ z, t₀+S z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50)) ∧
    (∀ j : Fin 2, Function.Periodic (fun y => t₀+S y) (Pi.single j (2*Real.pi))) ∧
    ∀ y z, (t₀+S y)-(t₀+S z) ≤ 9/16*dist y z := by
  refine ⟨?_,graph.absolute_periodic,?_⟩
  · intro z
    obtain ⟨lo,hi⟩ := graph.bounds z
    refine ⟨?_,add_le_add le_rfl (hi.trans hb)⟩
    by_contra! h
    have no := (impact_at_angle (fun _ => rfl) (graph.touch z)).2
    apply no
    apply arr.inside
    change 0 ≤ Cartesian.time 2 (event _ _ _) ∧
      Cartesian.time 2 (event _ _ _) < T (Cartesian.longitudinal 2 (event _ _ _)) - ε^50/2
    rw [FullAtlas.time_event,FullAtlas.long_event,plateau (Cartesian.longitudinal 2 (Y z)) ((place z).trans room)]
    exact ⟨(add_pos hp (ha.trans_le lo)).le,by linarith only [h]⟩
  intro y z
  have bound : 4*κ*b₀ ≤ 9/16 := by
    have hh := mul_le_mul_of_nonneg_left (show b₀ ≤ 1 by linarith only [short,hb])
      (show 0 ≤ 4*κ by positivity)
    linarith only [small,hh]
  rw [add_sub_add_left_eq_sub,dist_eq_norm]
  exact (le_abs_self _).trans
    ((graph.slope y z).trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _)))

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.impact_geometry
