import MHDFourCusp.EntryGuard

/-!
# A priori estimates on a regular graph from the fixed physical datum

The only assumptions about the solution are the MHD equations, regularity
and its values at time zero. In particular, remaining in a fixed small state
ball is a conclusion. No claim of existence up to the given graph is made.
-/

set_option autoImplicit false
namespace MHDFourCusp.Entry
open Filter Set Topology Wall MHD
open PlaneFlow (Below)
open PlaneRays (Background Entrance)
open scoped ContDiff
noncomputable section

/-- One constant D works throughout the graph for the state and in the
initial interval for every spatial derivative of each wave up to order N.
After separation the stronger estimates apply in the appropriate charts. -/
structure Bounds (U : Wall.Field State) (N n : ℕ) (τ D R G I B H C L A δ ε : ℝ)
    (z : Point) : Prop where
  state : ‖U z - rest‖ ≤ D*ε
  early : z.1 ≤ τ → All U N z (D*ε)
  late : τ ≤ z.1 → Bootstrap.Estimate U slope N n R G I B H C L A δ ε z

variable {T : ℝ → ℝ} {U : Wall.Field State} {N n : ℕ}
  {r τ D R G I B H C L A δ b ε : ℝ}

theorem extend_bounds (d : RegularData T U b ε) (hr : 0 < r) (hsmall : D*ε < r/2)
    (hi : ∀ x, U (0,x) ∈ Metric.ball rest r)
    (hb : ∀ z, Below (reduced T U r) z → z.1-τ ≤ L/ε →
      Bounds U N n τ D R G I B H C L A δ ε z)
    (z : Point) (hz : Below T z) (hl : z.1-τ ≤ L/ε) :
    Bounds U N n τ D R G I B H C L A δ ε z := by
  apply hb z _ hl
  apply no_exit d hz hr hi
  intro y hy hred
  rw [Metric.mem_ball,dist_eq_norm]
  exact (hb _ hred ((sub_le_sub_right hy.1.2 τ).trans hl)).state.trans_lt hsmall

theorem cost_small (D : ℝ) (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), D*ε < r/2 := by
  apply eventually_nhdsWithin_of_eventually_nhds
  exact (continuous_const.mul continuous_id).continuousAt.eventually_lt
    continuousAt_const (by simpa using half_pos hr)

theorem physical_estimate (N : ℕ) (hn : 2 ≤ n)
    (hr : 0 < r) (ho : Metric.closedBall rest r ⊆ oblique)
    (bound : ∀ i, ∀ u ∈ Metric.closedBall rest r, |eigenvalue i u| < 2)
    (e : Entrance (Metric.closedBall rest r) τ A δ)
    (ha : radius δ n < A) (hl : 0 ≤ L) :
    ∃ D R G I B H C : ℝ, 0 < D ∧ 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
      StrongEstimate.Coeff (Metric.closedBall rest R) G ∧ 0 < I ∧
      StrongEstimate.baseline N I G L < B ∧ B ≤ H ∧ 0 ≤ C ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, RegularData T U b ε →
        ∀ z, Below T z → z.1-τ ≤ L/ε →
          Bounds U N n τ D R G I B H C L A δ ε z := by
  obtain ⟨R,G,I,B,H,C,hR,hs,co,hI,hB,hH,hC,late⟩ :=
    regional_from_data N hn (isCompact_closedBall rest r) ho e ha hl
  obtain ⟨M,hi⟩ := initial N
  obtain ⟨C₀,hC₀⟩ := costs N (isCompact_closedBall rest r) ho
  obtain ⟨G₀,hG₀⟩ := StrongEstimate.compact_coeff (isCompact_closedBall rest r) ho
  let D := max (2*M) (max (StrongEstimate.total G₀*(2*M)*τ + M)
    (StrongEstimate.stateCost G I B L A δ))
  have d₁ : 2*M ≤ D := le_max_left _ _
  have d₂ : StrongEstimate.total G₀*(2*M)*τ + M ≤ D :=
    (le_max_left _ _).trans (le_max_right _ _)
  have d₃ : StrongEstimate.stateCost G I B L A δ ≤ D :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hM := hi.pos
  refine ⟨D,R,G,I,B,H,C,lt_of_lt_of_le (by positivity) d₁,hR,hs,co,hI,hB,hH,hC,?_⟩
  filter_upwards [late,small_window hi hC₀ e.time_pos,cost_small D hr,self_mem_nhdsWithin]
    with ε hlate early sm he T U b d
  have he' : 0 < ε := he
  have h₀ := initial_ball d hi he' (r := r)
    ((mul_le_mul_of_nonneg_right (show M ≤ D by linarith) he'.le).trans_lt
      (sm.trans (half_lt_self hr)))
  obtain ⟨bg,dat⟩ := reduce_data d h₀ bound
  have hw := early _ _ _ bg dat
  have hq := hlate _ _ _ bg dat
  apply extend_bounds d hr sm h₀
  intro z hz len
  refine ⟨?_,?_,fun ht => hq z hz ht len⟩
  · rcases le_total z.1 τ with l|l
    · exact (hw.state hG₀ hz l).trans (mul_le_mul_of_nonneg_right d₂ he'.le)
    · exact (hq z hz l len).stateBound.trans (mul_le_mul_of_nonneg_right d₃ he'.le)
  · intro ht j m hm
    exact (hw.all hz ht j m hm).trans (mul_le_mul_of_nonneg_right d₁ he'.le)

/-- The strict speed and two-state gap bounds hold together on a ball
chosen before the background solution. The gap may be arbitrarily close
to the rest value 1. -/
theorem gap_ball (hd : δ < 1) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      (∀ i, ∀ u ∈ Metric.closedBall rest r, |eigenvalue i u| < 2) ∧
      PlaneRays.Gap (Metric.closedBall rest r) δ := by
  obtain ⟨d,h₁,hsub,speed,_⟩ := PlaneRays.rest_neighborhood
  have he : ∀ᶠ u in 𝓝 rest, ∀ i : Family, |eigenvalue i u - i.c| < (1-δ)/2 := by
    apply eventually_all.mpr
    intro i
    exact ((eigenvalue_smooth i rest_oblique).continuousAt.sub
      (continuousAt_const (y := i.c))).abs.eventually_lt continuousAt_const (by
        rw [eigenvalue_rest,sub_self,abs_zero]
        linarith)
  obtain ⟨s,h₂,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  have sub := Metric.closedBall_subset_closedBall (x := rest) (min_le_left d s)
  refine ⟨min d s,lt_min h₁ h₂,sub.trans hsub,fun i u hu => speed i u (sub hu),?_⟩
  intro i j hij u hu v hv
  have sub' := Metric.closedBall_subset_closedBall (x := rest) (min_le_right d s)
  have a := (abs_lt.mp (hb (sub' hu) i)).2
  have b' := (abs_lt.mp (hb (sub' hv) j)).1
  linarith only [a,b',rest_gap (Family.lt_iff.mp hij)]

/-- Uniform estimate on the full regular portion of the physical graph,
from the common compact datum at time zero. The two scales τ and L/ε
are separated. All parameters in the bounds are chosen before ε.
In particular, for δ = 1/2 the cubic gain requires only A > 17
and τ > 4A. -/
theorem uniform_graph (N : ℕ) (hn : 2 ≤ n) (hd : 0 < δ) (hd' : δ < 1)
    (ha : radius δ n < A) (ht : 2*A < δ*τ) (hl : 0 ≤ L) :
    ∃ D R G I B H C : ℝ, 0 < D ∧ 0 < R ∧ Metric.closedBall rest R ⊆ oblique ∧
      StrongEstimate.Coeff (Metric.closedBall rest R) G ∧ 0 < I ∧
      StrongEstimate.baseline N I G L < B ∧ B ≤ H ∧ 0 ≤ C ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T U b, RegularData T U b ε →
        ∀ z, Below T z → z.1-τ ≤ L/ε →
          Bounds U N n τ D R G I B H C L A δ ε z := by
  obtain ⟨r,hr,ho,hv,gap⟩ := gap_ball hd'
  have hA := zero_lt_one.trans_le (radius_one hd n) |>.trans ha
  exact physical_estimate N hn hr ho hv ⟨gap,hA,hd,ht⟩ ha hl

end
end MHDFourCusp.Entry

