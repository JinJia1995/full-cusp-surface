import SobolevMollifier
import SliceNorm
import CartesianSystem
import CartesianMeasure

/-!
# Uniform restart bounds for a localized field

Convolve in all four variables. The same sequence works on every
time slice in a fixed interval, so the restart time may be chosen
after the lifespan has been fixed. The closed ball of admissible
states is preserved by averaging. On the infinite spatial cylinder
the regularized field is constant outside a slightly larger interval.

Only the convolution kernel is compactly supported. To commute a
derivative with averaging at x, first multiply the data by a smooth
function equal to one in a ball about x containing all the arguments
used by the convolution, even when x moves slightly.
-/
namespace Cusp.FullRestart
open Set Filter MeasureTheory Cartesian Chain Strip StripNorm SimpleWave Reg Entry
open scoped Topology ContDiff Convolution Pointwise
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Average

def bump (i : ℕ) : ContDiffBump (0 : Space 2) :=
  let r := min 1 (1 / ((i : ℝ)+1))
  have hr : 0 < r := lt_min one_pos (by positivity)
  ⟨r/2,r,half_pos hr,half_lt_self hr⟩

theorem width (i : ℕ) : (bump i).rOut ≤ 1 := min_le_left _ _

theorem shrink : Tendsto (fun i => (bump i).rOut) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := (1:ℝ))).min tendsto_one_div_add_atTop_nhds_zero_nat
  rw [min_eq_right zero_le_one] at h
  exact h

def op (i : ℕ) (V : Space 2 → E) :=
  ((bump i).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ,volume] V)

theorem smooth (i : ℕ) {V : Space 2 → E} (c : Continuous V) : ContDiff ℝ ∞ (op i V) :=
  HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (f := (bump i).normed volume) (bump i).hasCompactSupport_normed
      (bump i).contDiff_normed c.locallyIntegrable

theorem periodic (i : ℕ) {V : Space 2 → E} {v : Space 2} (p : Function.Periodic V v) :
    Function.Periodic (op i V) v := by
  intro x
  unfold op
  rw [convolution_def,convolution_def]
  apply integral_congr_ae
  exact Eventually.of_forall (fun y => by dsimp only; rw [add_sub_right_comm,p _])

theorem same (i : ℕ) {V W : Space 2 → E} (x : Space 2)
    (eq : ∀ y ∈ Metric.ball x 1, V y = W y) : op i V x = op i W x := by
  unfold op
  rw [convolution_def,convolution_def]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  by_cases h : (bump i).normed volume y = 0
  · rw [h,map_zero];simp
  have mem : y ∈ Function.support ((bump i).normed volume) := h
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at mem
  rw [eq _ (show x-y ∈ Metric.ball x 1 from by
    simpa [Metric.mem_ball,dist_eq_norm] using mem.trans_le (width i))]

theorem derivative (i : ℕ) {V : Space 2 → E} (reg : ContDiff ℝ 1 V)
    (j : Index 2) : directional e j (op i V) = op i (directional e j V) := by
  funext x
  let χ : ContDiffBump x := ⟨2,3,by norm_num,by norm_num⟩
  let W := (χ : Space 2 → ℝ) • V
  have compact : HasCompactSupport W := χ.hasCompactSupport.smul_right
  have c : ContDiff ℝ 1 W := χ.contDiff.smul reg
  have bundle : ∀ᶠ w in 𝓝 x, op i V w = op i W w := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with w hw
    apply same
    intro z hz
    have root : z ∈ Metric.closedBall x χ.rIn :=
      (dist_triangle z w x).trans ((add_le_add (Metric.mem_ball.mp hz).le
        (Metric.mem_ball.mp hw).le).trans (by change (1 : ℝ)+1 ≤ 2;norm_num))
    simp [W,χ.one_of_mem_closedBall root]
  have germ : op i V =ᶠ[𝓝 x] op i W := bundle
  have eq : op i (directional e j W) x = op i (directional e j V) x := by
    apply same
    intro w hw
    have interior : w ∈ Metric.ball x χ.rIn :=
      (Metric.mem_ball.mp hw).trans (by change (1:ℝ) < 2;norm_num)
    have agree : W =ᶠ[𝓝 w] V := by
      filter_upwards [χ.eventuallyEq_one_of_mem_ball interior] with z hz
      change χ z = 1 at hz
      simp [W,hz]
    exact congrArg (fun L : Space 2 →L[ℝ] E => L (e j)) (agree.fderiv_eq (𝕜 := ℝ))
  have loc : LocallyIntegrable ((bump i).normed volume) volume :=
    (bump i).continuous_normed.locallyIntegrable
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have rate := compact.hasFDerivAt_convolution_right L loc c x
  unfold directional
  rw [germ.fderiv_eq (𝕜 := ℝ)]
  unfold op
  rw [rate.fderiv,convolution_precompR_apply L loc (compact.fderiv ℝ)
    (c.continuous_fderiv le_rfl)]
  exact eq

theorem commute {n : ℕ} (i : ℕ) {V : Space 2 → E} (reg : ContDiff ℝ n V)
    (α : List (Index 2)) (ha : α.length ≤ n) :
    mixed e α (op i V) = op i (mixed e α V) ∧ Continuous (mixed e α V) := by
  induction α generalizing n V with
  | nil => exact ⟨rfl,reg.continuous⟩
  | cons j α ih =>
    cases n with
    | zero => simp at ha
    | succ n =>
      rw [mixed_cons,mixed_cons,derivative i (reg.of_le (by simp))]
      exact ih ((reg.fderiv_right (m := n) (by simp)).clm_apply contDiff_const)
        (by simpa using ha)

variable [FiniteDimensional ℝ E]

theorem limit {V : Space 2 → E} (c : Continuous V) (x : Space 2) :
    Tendsto (fun i => op i V x) atTop (𝓝 (V x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous shrink c x

theorem bound (i : ℕ) {V : Space 2 → E} (c : Continuous V)
    (p : E) {r : ℝ} (hr : 0 ≤ r) (x : Space 2)
    (within : ∀ z ∈ Metric.ball x 1, dist (V z) p ≤ r) :
    dist (op i V x) p ≤ r :=
  dist_convolution_le hr (bump i).support_normed_eq.subset (bump i).nonneg_normed
    (bump i).integral_normed c.aestronglyMeasurable
      (fun z hz => within z (Metric.ball_subset_ball (width i) hz))

theorem tail (i : ℕ) {V : Space 2 → E} (c : Continuous V) (p : E) {d : ℝ}
    (out : ∀ x, d ≤ |longitudinal 2 x| → V x = p) (x : Space 2)
    (far : d+1 < |longitudinal 2 x|) :
    op i V =ᶠ[𝓝 x] (fun _ => p) := by
  filter_upwards [((longitudinal 2).continuous.abs.tendsto x).eventually
    (Ioi_mem_nhds far)] with z hz
  apply dist_le_zero.mp
  apply bound i c p le_rfl
  intro y hy
  have dif : |longitudinal 2 z - longitudinal 2 y| < 1 := by
    have b := (norm_le_pi_norm (z-y) (some 0)).trans_lt
      (show ‖z-y‖ < 1 by rw [← dist_eq_norm,dist_comm];exact hy)
    rw [Real.norm_eq_abs] at b
    exact b
  change d+1 < |longitudinal 2 z| at hz
  have tri := abs_sub_abs_le_abs_sub (longitudinal 2 z) (longitudinal 2 y)
  rw [out _ (by linarith only [dif,hz,tri]),dist_self]
set_option maxHeartbeats 650000 in
theorem on_compact {V : Space 2 → E} (c : ContDiff ℝ 10 V)
    {S : Set (Space 2)} (hs : IsCompact S) :
    ∀ W : Finset (List (Index 2)), (∀ α ∈ W, α.length ≤ 10) →
    ∃ M : ℝ, ∀ i x, x ∈ S → ∀ α ∈ W,
      ‖mixed e α (op i V) x‖ ≤ M := by
  intro W size
  let S' := S + Metric.closedBall (0 : Space 2) 1
  have thick : IsCompact S' := hs.add (isCompact_closedBall _ _)
  have global (α : List (Index 2)) (ha : α ∈ W) :
      ∃ M : ℝ, ∀ x ∈ S', ‖mixed e α V x‖ ≤ M :=
    thick.exists_bound_of_continuousOn (commute (n := 10) 0 c α (size α ha)).2.continuousOn
  choose! M hM using global
  let A := fun α => max 0 (M α)
  have nonneg (α : List (Index 2)) (_ : α ∈ W) : 0 ≤ A α := le_max_left _ _
  refine ⟨∑ α ∈ W, A α,?_⟩
  intro i x hx α ha
  obtain ⟨eq,cont⟩ := commute (n := 10) i c α (size α ha)
  rw [eq,← dist_zero_right]
  apply le_trans _ (Finset.single_le_sum nonneg ha)
  apply bound i cont 0 (nonneg α ha) x
  intro z hz
  have hz' : z ∈ S' := by
    refine ⟨x,hx,z-x,?_,(add_comm x (z-x)).trans (sub_add_cancel z x)⟩
    rw [Metric.mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact (Metric.mem_ball.mp hz).le
  rw [dist_zero_right]
  exact (hM α ha z hz').trans (le_max_right _ _)

end Average

variable [FiniteDimensional ℝ E] {R : ℝ}

set_option maxHeartbeats 650000 in
theorem mollify (hr : 0 < R) (period : Fin 2 → ℝ) (hp : ∀ j, 0 < period j)
    (p : E) (V : Space 2 → E) (smooth : ContDiff ℝ 10 V)
    (periodic : ∀ j, Function.Periodic V ((axes hr period hp).period j))
    {d ρ : ℝ} (hd : 0 < d) (hρ : 0 < ρ)
    (range : ∀ x, V x ∈ Metric.closedBall p ρ)
    (tail : ∀ x, d ≤ |longitudinal 2 x| → V x = p) (t : ℝ) :
    ∃ C > 0, ∃ g : ℕ → Space 2 → E,
      (∀ i, ContDiff ℝ ∞ (g i)) ∧
      (∀ i j, Function.Periodic (g i) ((axes hr period hp).period j)) ∧
      (∀ i, ∀ s ∈ Icc (t-1) (t+1),
        SliceBound (axes hr period hp) (cylinderVolume hr period hp)
          ((fun _ : ℝ => p) ∘ longitudinal 2) (Metric.closedBall p ρ) (g i) s C) ∧
      (∀ x, Tendsto (fun i => g i x) atTop (𝓝 (V x))) := by
  let ax := axes hr period hp
  let m := cylinderVolume hr period hp
  let base := fun _ : Space 2 => p
  let S := centerSet (lower R) (upper R period) 0 (d+1)
  let I := Icc (t-1) (t+1)
  have compact : IsCompact S := center_compact _ _ _ _
  have region : IsCompact (Function.uncurry ax.cylinder '' (I ×ˢ S)) :=
    (isCompact_Icc.prod compact).image ax.cylinder_continuous
  obtain ⟨M,inner⟩ := Average.on_compact smooth region
    (Cell.spatialWords (none : Index 2) (2*Weights.sob (2+1)+2))
      (fun _ ha => (Cell.mem_spatialWords.mp ha).1.trans (by decide))
  have base_reg : ContDiff ℝ ∞ base := contDiff_const
  obtain ⟨B,hB⟩ := Reg.slice_norm ax m (t-1) (t+1) 0 (d+1) base base_reg M 0
  refine ⟨max 1 B,one_pos.trans_le (le_max_left _ _),fun i => Average.op i V,
    fun i => Average.smooth i smooth.continuous,fun i j => Average.periodic i (periodic j),?_,
    Average.limit smooth.continuous⟩
  intro i s hs
  have far (z) (hz : z ∉ S) : Average.op i V =ᶠ[𝓝 (ax.cylinder s z)] base := by
    apply Average.tail i smooth.continuous p tail
    rw [(ax.cylinder_coord s z).2]
    change ¬ |z.1-0| ≤ 3*(d+1) at hz
    rw [sub_zero] at hz
    linarith only [not_le.mp hz,hd]
  let N := 2*Weights.sob (2+1)+1
  have integrable : Integrable
      (fun z => spatialDensity e none N base base (ax.cylinder s z)) m := by
    simp [spatialDensity]
  have zero : (∫ z, spatialDensity e none N base base (ax.cylinder s z) ∂m) ≤ 0 := by
    simp [spatialDensity]
  have sg := Average.smooth i smooth.continuous
  refine ⟨fun z => Average.bound i smooth.continuous p hρ.le _ (fun x _ => range x),?_,?_⟩
  · exact integrable_of_exterior e none N m (ax.cylinder s)
      (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id))
      _ base base sg base_reg base_reg compact far integrable
  · apply le_trans _ (le_max_right 1 B)
    refine hB s hs _ base sg base_reg far integrable zero ?_
    intro z hz α ha
    exact inner i _ ⟨(s,z),⟨hs,hz⟩,rfl⟩ α ha

end
end Cusp.FullRestart

#print axioms Cusp.FullRestart.mollify
