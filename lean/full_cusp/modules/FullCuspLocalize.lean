import FullCuspWindow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# A periodic extension of a local space-time germ

The construction works in the source. Each angular increment is replaced
by a smooth periodic function that agrees with the increment near zero.
All increments are then cut off on the scale of a neighborhood where
the given field is regular and stays in the prescribed state ball.
Cutting off the full displacement in the longitudinal variable makes
the field constant outside a fixed interval, uniformly in time.
-/

namespace Cusp.FullClock
open Cartesian Set Filter
open scoped Topology ContDiff Real
noncomputable section

namespace Localize

def trim (χ : ContDiffBump (0:ℝ)) (u : ℝ) := χ u * u

theorem trim_bound (χ : ContDiffBump (0:ℝ)) (u : ℝ) : |trim χ u| ≤ χ.rOut := by
  rcases le_total χ.rOut |u| with h|h
  · have zero := χ.zero_of_le_dist (x := u) (by rw [dist_zero_right,Real.norm_eq_abs];exact h)
    rw [trim,zero,zero_mul,abs_zero]
    exact χ.rOut_pos.le
  rw [trim,abs_mul,abs_of_nonneg χ.nonneg]
  exact (mul_le_of_le_one_left (abs_nonneg _) χ.le_one).trans h

theorem trim_regular (χ : ContDiffBump (0:ℝ)) : ContDiff ℝ 10 (trim χ) :=
  χ.contDiff.mul contDiff_id

theorem trim_eq (χ : ContDiffBump (0:ℝ)) : trim χ =ᶠ[𝓝 0] id := by
  filter_upwards [χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self χ.rIn_pos)] with u hu
  change χ u = 1 at hu
  simp [trim,hu]

def inner : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

/-- A periodic replacement for the angle near zero. Cutting off the input
of the arcsine keeps it away from its two branch endpoints. -/
def angle (u : ℝ) := Real.arcsin (trim inner (Real.sin u))

theorem angle_regular : ContDiff ℝ 10 angle := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  let x := trim inner (Real.sin u)
  have hx : |x| < 1 := (trim_bound inner _).trans_lt (by norm_num [inner])
  have pos : 0 < Real.cos (Real.arcsin x) := by
    rw [Real.cos_arcsin]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_abs x,abs_nonneg x])
  have reg : ContDiffAt ℝ 10 Real.arcsin x :=
    Real.sinPartialHomeomorph.contDiffAt_symm_deriv pos.ne' (abs_lt.mp hx)
      (Real.hasDerivAt_sin _) Real.contDiff_sin.contDiffAt
  exact reg.comp u ((trim_regular inner).comp Real.contDiff_sin).contDiffAt

theorem angle_eq : angle =ᶠ[𝓝 0] id := by
  have hs : Tendsto Real.sin (𝓝 0) (𝓝 0) := by simpa using Real.continuous_sin.tendsto 0
  have hp : 0 < π/2 := by positivity
  filter_upwards [hs.eventually (trim_eq inner),Icc_mem_nhds (neg_lt_zero.mpr hp) hp] with u hu ht
  rw [angle,hu,id_eq,id_eq]
  exact Real.arcsin_sin' ht

def inc (j : Index 2) : ℝ → ℝ := if j = none ∨ j = some 0 then id else angle

theorem inc_regular (j : Index 2) : ContDiff ℝ 10 (inc j) := by
  unfold inc
  split
  · exact contDiff_id
  · exact angle_regular

theorem inc_eq (j : Index 2) : inc j =ᶠ[𝓝 0] id := by
  unfold inc
  split
  · exact EventuallyEq.rfl
  · exact angle_eq

def step (χ : ContDiffBump (0:ℝ)) (x : Space 2) : Space 2 :=
  fun j => trim χ (inc j (x j))

theorem step_regular (χ : ContDiffBump (0:ℝ)) : ContDiff ℝ 10 (step χ) := by
  apply contDiff_pi.mpr
  intro j
  exact ((trim_regular χ).comp (inc_regular j)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Index 2 => ℝ) j).contDiff

theorem step_eq (χ : ContDiffBump (0:ℝ)) : step χ =ᶠ[𝓝 0] id := by
  have hj : ∀ j : Index 2, ∀ᶠ x : Space 2 in 𝓝 0, step χ x j = x j := by
    intro j
    have ht : Tendsto (fun x : Space 2 => x j) (𝓝 0) (𝓝 0) :=
      (continuous_apply j).tendsto 0
    filter_upwards [ht.eventually (inc_eq j),ht.eventually (trim_eq χ)] with x hi hh
    exact (congrArg (trim χ) hi).trans hh
  filter_upwards [eventually_all.mpr hj] with x h
  exact funext h

theorem step_periodic (χ : ContDiffBump (0:ℝ)) (i : Fin 2) :
    Function.Periodic (step χ) ((2*π) • e (some i.succ)) := by
  intro x
  ext j
  by_cases hj : j = some i.succ
  · subst j
    simp [step,e,inc,angle,Real.sin_add_two_pi]
  · simp [step,e,Pi.single_eq_of_ne hj]

def offset (χ : ContDiffBump (0:ℝ)) (x : Space 2) : Space 2 :=
  χ (longitudinal 2 x) • step χ x

theorem offset_regular (χ : ContDiffBump (0:ℝ)) : ContDiff ℝ 10 (offset χ) :=
  (χ.contDiff.comp (longitudinal 2).contDiff).smul (step_regular χ)

theorem offset_eq (χ : ContDiffBump (0:ℝ)) : offset χ =ᶠ[𝓝 0] id := by
  have hl : Tendsto (longitudinal 2) (𝓝 0) (𝓝 0) := by
    simpa using (longitudinal 2).continuous.tendsto 0
  have one := χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self χ.rIn_pos)
  filter_upwards [hl.eventually one,step_eq χ] with x hx hh
  change χ (longitudinal 2 x) = 1 at hx
  rw [offset,hx,hh,one_smul]

theorem offset_periodic (χ : ContDiffBump (0:ℝ)) (i : Fin 2) :
    Function.Periodic (offset χ) ((2*π) • e (some i.succ)) := by
  intro x
  rw [offset,offset,step_periodic χ i x]
  simp [longitudinal,e]

theorem offset_bound (χ : ContDiffBump (0:ℝ)) (x : Space 2) : ‖offset χ x‖ ≤ χ.rOut := by
  rw [offset,norm_smul,Real.norm_eq_abs,abs_of_nonneg χ.nonneg]
  apply (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans
  rw [pi_norm_le_iff_of_nonneg χ.rOut_pos.le]
  intro j
  exact trim_bound χ _

theorem offset_zero (χ : ContDiffBump (0:ℝ)) (x : Space 2)
    (hx : χ.rOut ≤ |longitudinal 2 x|) : offset χ x = 0 := by
  rw [offset,χ.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact hx),zero_smul]

end Localize

open Localize

/-- Localize without changing any derivative of the given germ. The
longitudinal tails are fixed simultaneously for all times. -/
theorem localize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Space 2 → E} {p : Space 2} {Ω : Set E}
    (domain : IsOpen Ω) (inside : V p ∈ Ω) (smooth : ContDiffAt ℝ 10 V p) :
    ∃ (W : Space 2 → E) (d ρ : ℝ), 0 < d ∧ 0 < ρ ∧
      Metric.closedBall (V p) ρ ⊆ Ω ∧ W =ᶠ[𝓝 p] V ∧ ContDiff ℝ 10 W ∧
      (∀ j : Fin 2, Function.Periodic W ((2*π) • e (some j.succ))) ∧
      (∀ x, W x ∈ Metric.closedBall (V p) ρ) ∧
      (∀ x, d ≤ |longitudinal 2 x| → W x = V p) := by
  obtain ⟨ρ,hρ,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (domain.mem_nhds inside)
  have near : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ 10 V x ∧ V x ∈ Metric.closedBall (V p) ρ :=
    (smooth.eventually (by simp)).and
      (smooth.continuousAt.eventually (Metric.closedBall_mem_nhds _ hρ))
  obtain ⟨r,hr,good⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp near
  let χ : ContDiffBump (0:ℝ) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let P : Space 2 → Space 2 := fun x => p + offset χ (x-p)
  have mem (x : Space 2) : P x ∈ Metric.closedBall p r := by
    rw [Metric.mem_closedBall,dist_eq_norm]
    simp only [P,add_sub_cancel_left]
    exact offset_bound χ _
  refine ⟨V ∘ P, |longitudinal 2 p|+r, ρ,by positivity,hρ,ball,?_,?_,?_,
    fun x => (good (mem x)).2,?_⟩
  · have tend : Tendsto (fun x => x - p) (𝓝 p) (𝓝 0) := by
      simpa using (show Tendsto (fun x => x) (𝓝 p) (𝓝 p) from tendsto_id).sub_const p
    filter_upwards [tend.eventually (offset_eq χ)] with x hx
    simp [P,hx]
  · have cp : ContDiff ℝ 10 P :=
      contDiff_const.add ((offset_regular χ).comp (contDiff_id.sub contDiff_const))
    exact contDiff_iff_contDiffAt.mpr fun x => (good (mem x)).1.comp x cp.contDiffAt
  · intro i x
    simp only [Function.comp_apply,P,add_sub_right_comm x _ p,offset_periodic χ i (x-p)]
  · intro x hx
    have big : χ.rOut ≤ |longitudinal 2 (x-p)| := by
      change r ≤ _
      rw [map_sub]
      linarith only [hx,abs_sub_abs_le_abs_sub (longitudinal 2 x) (longitudinal 2 p)]
    simp [P,offset_zero χ _ big]

end
end Cusp.FullClock

#print axioms Cusp.FullClock.localize
