import MHDFourCusp.TiltedRestart27Limit
import MHDFourCusp.TiltedRestart27ArrivalJets

/-!
# Classical regularity at the initial trace of the common limit

The Hessian bound is used at strictly positive times. Continuity of
each first derivative relative to the physical half-space extends the
Lipschitz estimate up to time zero. Thus the same limiting field
satisfies the one-sided smoothness required by Development.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional RegularCost FullBoundary
open scoped ContDiff
variable {T : ℝ → ℝ} {ε D r B m L F c H : ℝ} {n N p q : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile}
  {ξ : ℕ → Space → State} {d : ∀ i : ℕ, Development (perturbedProblem ε (ξ i))}

def future : Set Point := {z | 0 < clock z}

theorem future_open : IsOpen future := isOpen_lt continuous_const clock.continuous

theorem future_convex : Convex ℝ future := convex_halfSpace_gt clock.isLinear 0

theorem future_closure : closure future = world 2 := by
  have ho : IsOpenMap clock := isOpenMap_eval none
  rw [show future = clock ⁻¹' Ioi 0 from rfl,
    ← ho.preimage_closure_eq_closure_preimage clock.continuous,closure_Ioi]
  rfl

theorem world_unique : UniqueDiffOn ℝ (world 2) := by
  apply uniqueDiffOn_convex (convex_halfSpace_ge clock.isLinear 0)
  exact ⟨FullAtlas.event 1 0 0,mem_interior_iff_mem_nhds.mpr (world_nhds (by simp))⟩

theorem dense_positive {O : Set Point} (ho : IsOpen O) :
    world 2 ∩ O ⊆ closure (future ∩ O) := by
  rw [inter_comm (world 2),inter_comm future,← future_closure]
  exact ho.inter_closure

theorem trace_box {O : Set Point} (op : IsOpen O) (conv : Convex ℝ O)
    {f : ℕ → Divergence.Field}
    (reg : ∀ i, ContDiffOn ℝ 1 (f i) (world 2 ∩ O))
    (smooth : ∀ i z, z ∈ future ∩ O → ContDiffAt ℝ ∞ (f i) z)
    (hH : 0 ≤ H)
    (hB : ∀ i z, z ∈ future ∩ O →
      ‖f i z‖ ≤ H ∧ ‖fderiv ℝ (f i) z‖ ≤ H ∧
      ‖fderiv ℝ (fderiv ℝ (f i)) z‖ ≤ H) :
    ContDiffOn ℝ 1 (value f) (world 2 ∩ O) ∧
    (∀ z ∈ world 2 ∩ O, Tendsto (fun i => f i z) along (𝓝 (value f z))) ∧
    (∀ z ∈ future ∩ O, Tendsto (fun i => fderiv ℝ (f i) z) along
      (𝓝 (fderiv ℝ (value f) z))) := by
  let s := world 2 ∩ O
  let t := future ∩ O
  let d := fun i => fderivWithin ℝ (f i) s
  have su : UniqueDiffOn ℝ s := world_unique.inter op
  have sc : Convex ℝ s := (convex_halfSpace_ge clock.isLinear 0).inter conv
  have sub : t ⊆ s := fun y hz => ⟨(show 0 < clock y from hz.1).le,hz.2⟩
  have dense : s ⊆ closure t := dense_positive op
  have tn (z) (hz : z ∈ t) : s ∈ 𝓝 z := inter_mem (world_nhds hz.1) (op.mem_nhds hz.2)
  have deriv (i : ℕ) (z) (hz : z ∈ s) : HasFDerivWithinAt (f i) (d i z) s z :=
    ((reg i).differentiableOn le_rfl z hz).hasFDerivWithinAt
  have eq (i : ℕ) (z) (hz : z ∈ t) : d i z = fderiv ℝ (f i) z :=
    fderivWithin_of_mem_nhds (tn z hz)
  have cd (i : ℕ) : ContinuousOn (d i) s := (reg i).continuousOn_fderivWithin su le_rfl
  have bound (i : ℕ) (z) (hz : z ∈ s) : ‖f i z‖ ≤ H ∧ ‖d i z‖ ≤ H :=
    ⟨ContinuousWithinAt.closure_le (dense hz) (((reg i).continuousOn z hz).mono sub).norm
        continuousWithinAt_const (fun y hy => (hB i y hy).1),
      ContinuousWithinAt.closure_le (dense hz) ((cd i z hz).mono sub).norm
        continuousWithinAt_const (fun y hy => by rw [eq i y hy]; exact (hB i y hy).2.1)⟩
  have lip₀ (i : ℕ) (v) (hv : v ∈ t) (w) (hw : w ∈ t) :
      ‖d i w - d i v‖ ≤ H*‖w-v‖ := by
    rw [eq i v hv,eq i w hw]
    exact (future_convex.inter conv).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => ((smooth i z hz).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp)) (fun z hz => (hB i z hz).2.2) hv hw
  have lip (i : ℕ) (v) (hv : v ∈ s) (w) (hw : w ∈ s) :
      ‖d i w - d i v‖ ≤ H*‖w-v‖ := by
    refine ContinuousWithinAt.closure_le (dense hv)
      (continuousWithinAt_const.sub ((cd i v hv).mono sub)).norm
      (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id).norm) ?_
    intro y hy
    exact ContinuousWithinAt.closure_le (dense hw)
      (((cd i w hw).mono sub).sub continuousWithinAt_const).norm
      (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const).norm)
      (lip₀ i y hy)
  obtain ⟨reg',lim⟩ := first f d hH sc (Eventually.of_forall deriv)
    (Eventually.of_forall bound) (Eventually.of_forall lip)
  refine ⟨reg',fun z hz => (lim z hz).2.1,?_⟩
  intro z hz
  have hx := lim z (sub hz)
  rw [(hx.1.hasFDerivAt (tn z hz)).fderiv]
  exact hx.2.2.congr' (Eventually.of_forall fun i => eq i z hz)

theorem on_roof (h : Ready ε 1 D r C T U τ a x)
    (he : ε ≤ 1) (ball : Ball c) (hc : ε^q/2+L*ε ≤ c) (hL : 0 ≤ L)
    (ref : Reference N ε B m L n T U τ x) (hN : 5 ≤ N)
    (arr : ∀ i, Arrival N q F p T U (d i)) :
    let f := fun i => (d i).sol
    ∀ z ∈ lowerDomain T ε, ContDiffWithinAt ℝ 1 (value f) (world 2) z ∧
      Tendsto (fun i => f i z) along (𝓝 (value f z)) ∧
      (0 < clock z → Tendsto (fun i => fderiv ℝ (f i) z) along (𝓝 (fderiv ℝ (value f) z))) := by
  intro f z hz
  obtain ⟨H,hH,hb⟩ := derivative_bounds h he ball hc hL ref hN arr
  have above : ∀ᶠ y in 𝓝 z, clock y < T (axis y)-ε^50/2 :=
    clock.continuous.continuousAt.eventually_lt
      ((h.tops.smooth.continuous.comp axis.continuous).sub continuous_const).continuousAt hz.2
  obtain ⟨ρ,hρ,safe⟩ := Metric.mem_nhds_iff.mp above
  let O := Metric.ball z ρ
  have sub : world 2 ∩ O ⊆ lowerDomain T ε := fun _ hy => ⟨hy.1,safe hy.2⟩
  have sub' : future ∩ O ⊆ lowerDomain T ε := fun y hy => sub ⟨(show 0 < clock y from hy.1).le,hy.2⟩
  obtain ⟨reg,lim,der⟩ := trace_box (O := O) (f := f) Metric.isOpen_ball (convex_ball z ρ)
    (fun i y hy => ((d i).smooth y ((arr i).inside (sub hy))).mono inter_subset_left)
    (fun i y hy => (arr i).regular y (sub' hy) hy.1) hH
    (fun i y hy => hb i y (sub' hy) hy.1)
  have hzo : z ∈ O := Metric.mem_ball_self hρ
  exact ⟨(contDiffWithinAt_inter (Metric.ball_mem_nhds z hρ)).mp
    (reg z ⟨hz.1,hzo⟩),lim z ⟨hz.1,hzo⟩,fun ht => der z ⟨ht,hzo⟩⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.trace_box
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.on_roof
