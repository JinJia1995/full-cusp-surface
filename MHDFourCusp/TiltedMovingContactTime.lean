import MHDFourCusp.TiltedMovingPeriodic
import FiberMinimum

/-!
# Regularity from matching lower and upper time supports

The slope selection need not depend continuously on the center.
A uniform quadratic comparison implies a Lipschitz differential, by
testing the error at the other base point and one further point.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology Asymptotics
open FullCover (Angles Slope qCos rate)
open History (speed)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : ℝ}
    {T : E → ℝ} {L : E → E →L[ℝ] ℝ}

private theorem quadratic_differential
    (bound : ∀ z v, |T v - T z - L z (v-z)| ≤ K*‖v-z‖^2) (z) :
    HasFDerivAt T (L z) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply isLittleO_iff.mpr
  intro c hc
  have small : ∀ᶠ y : E in 𝓝 0, K*‖y‖ < c :=
    (show ContinuousAt (fun x : E => K*‖x‖) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using hc)
  filter_upwards [small] with y hy
  rw [Real.norm_eq_abs]
  have h := bound z (z+y)
  rw [add_sub_cancel_left,pow_two,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

theorem quadratic_gradient (hK : 0 ≤ K)
    (bound : ∀ z v, |T v - T z - L z (v-z)| ≤ K*‖v-z‖^2) (z v) :
    ‖L z - L v‖ ≤ 6*K*‖v-z‖ := by
  by_cases same : v = z
  · subst v
    simp
  let R := ‖v-z‖
  have hr : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr same)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  by_cases zero : x = 0
  · subst x
    simp
  have hx := norm_pos_iff.mpr zero
  let t := R/‖x‖
  have ht : 0 < t := div_pos hr hx
  let w := v + t • x
  have eq : w-v = t • x := add_sub_cancel_left _ _
  have radius : ‖w-v‖ = R := by
    rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact div_mul_cancel₀ R hx.ne'
  have step : ‖w-z‖ ≤ 2*R :=
    (norm_sub_le_norm_sub_add_norm_sub _ v _).trans (by rw [radius,two_mul])
  have hg : |T w - T z - L z (w-z)| ≤ K*(2*R)^2 :=
    (bound z w).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) step 2) hK)
  have hw := bound v w
  rw [radius] at hw
  have hv : |T v - T z - L z (v-z)| ≤ K*R^2 := bound z v
  have price : |(L z - L v) (t • x)| ≤ 6*K*R^2 := by
    rw [show w-z = (v-z) + (w-v) by abel,map_add] at hg
    rw [← eq,ContinuousLinearMap.sub_apply]
    exact abs_le.mpr ⟨by linarith only [(abs_le.mp hg).2,(abs_le.mp hw).1,(abs_le.mp hv).1],
      by linarith only [(abs_le.mp hg).1,(abs_le.mp hw).2,(abs_le.mp hv).2]⟩
  rw [map_smul,smul_eq_mul,abs_mul,abs_of_pos ht] at price
  rw [Real.norm_eq_abs]
  apply le_of_mul_le_mul_left _ ht
  exact price.trans_eq (by unfold t R; field_simp; ring)

theorem quadratic_c1 (hK : 0 ≤ K)
    (bound : ∀ z v, |T v - T z - L z (v-z)| ≤ K*‖v-z‖^2) :
    ContDiff ℝ 1 T ∧ (∀ z, HasFDerivAt T (L z) z) ∧
      ∀ z v, ‖fderiv ℝ T z - fderiv ℝ T v‖ ≤ 6*K*‖v-z‖ := by
  have d := quadratic_differential bound
  have lip : LipschitzWith ⟨6*K,by positivity⟩ L := by
    apply LipschitzWith.of_dist_le_mul
    intro z v
    rw [dist_eq_norm,dist_eq_norm,norm_sub_rev z]
    exact quadratic_gradient hK bound z v
  refine ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨L,lip.continuous,d⟩,d,?_⟩
  intro z v
  rw [(d z).fderiv,(d v).fderiv]
  exact quadratic_gradient hK bound z v

private theorem trig_remainders (x : ℝ) :
    |Real.sin x-x| ≤ 1/2*x^2 ∧ |1-Real.cos x| ≤ 1/2*x^2 := by
  have h₀ : (0:ℝ) ∈ Icc (-|x|) |x| := ⟨neg_nonpos.mpr (abs_nonneg _),abs_nonneg _⟩
  have h : x ∈ Icc (-|x|) |x| := abs_le.mp le_rfl
  have s := SimpleWave.fiber_taylor (f := Real.sin) (g := Real.cos)
    (k := fun t => -Real.sin t) (c := -1) (C := 1) h₀ h (by
      intro t _
      exact ⟨Real.hasDerivAt_sin t,Real.hasDerivAt_cos t,neg_le_neg (Real.sin_le_one t),
        neg_le.mp (Real.neg_one_le_sin t)⟩)
  have c := SimpleWave.fiber_taylor (f := Real.cos) (g := fun t => -Real.sin t)
    (k := fun t => -Real.cos t) (c := -1) (C := 1) h₀ h (by
      intro t _
      exact ⟨Real.hasDerivAt_cos t,(Real.hasDerivAt_sin t).neg,neg_le_neg (Real.cos_le_one t),
        neg_le.mp (Real.neg_one_le_cos t)⟩)
  simp only [Real.cos_zero,Real.sin_zero] at s c
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [s.1,s.2,c.1,c.2]

def angleRow (p : Slope) : Angles →L[ℝ] ℝ :=
  (p 0) • ContinuousLinearMap.proj 0 + (p 1) • ContinuousLinearMap.proj 1

theorem angleRow_bound (p : Slope) : ‖angleRow p‖ ≤ 2*‖p‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro x
  change ‖p 0 * x 0 + p 1 * x 1‖ ≤ _
  have term (j : Fin 2) : ‖p j * x j‖ ≤ ‖p‖*‖x‖ := by
    rw [norm_mul]
    exact mul_le_mul (PiLp.norm_apply_le p j) (norm_le_pi_norm x j) (norm_nonneg _) (norm_nonneg _)
  exact (norm_add_le _ _).trans ((add_le_add (term 0) (term 1)).trans_eq (by ring))

theorem speed_tangent {κ : ℝ} {p : Slope} (hp : ‖p‖ ≤ κ) (x : Angles) :
    |speed κ p x - 1 - angleRow p x| ≤ 2*κ*‖x‖^2 := by
  have hk := (norm_nonneg _).trans hp
  have term (j : Fin 2) : |p j*(Real.sin (x j) - x j) - κ*(1-Real.cos (x j))| ≤ κ*‖x‖^2 := by
    have coord : (x j)^2 ≤ ‖x‖^2 := by
      simpa only [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀
        (norm_nonneg _) (norm_le_pi_norm x j) 2
    have price := mul_le_mul_of_nonneg_left coord hk
    have pj : |p j| ≤ κ := by simpa using (PiLp.norm_apply_le p j).trans hp
    obtain ⟨hs,hc⟩ := trig_remainders (x j)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hk]
    linarith only [mul_le_mul pj hs (abs_nonneg _) hk,mul_le_mul_of_nonneg_left hc hk,price]
  have eq : speed κ p x - 1 - angleRow p x =
      (p 0*(Real.sin (x 0)-x 0)-κ*(1-Real.cos (x 0))) +
      (p 1*(Real.sin (x 1)-x 1)-κ*(1-Real.cos (x 1))) := by
    simp [speed,rate,qCos,FullCover.dot,angleRow]
    ring
  rw [eq]
  exact (abs_add_le _ _).trans ((add_le_add (term 0) (term 1)).trans_eq (by ring))

#print axioms quadratic_c1
#print axioms speed_tangent
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

/-!
# Differentiation of the actual first-contact time across the torus

Both estimates compare the same pressure label at the same physical
time in a single development. The first one uses the centered contact
to supply the lower time support. The second uses the neighboring
history and the curvature price of the first sheet.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles Slope)
open PressureRows (Chart)
open History (speed)

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {w : Budget}
  {a b : Strip.Point 2} {t₀ ε κ : ℝ} {i : Family} {T : Angles → ℝ} {X : Angles → Point}

theorem CenteredPencil.duration (h : CenteredPencil u q₀ t₀ i ε κ w a b T X)
    (z : Angles) : 0 < T z ∧ T z ≤ 2*ε^50 := by
  have cap := (h.sheet z).last.duration
  rw [← h.stop z]
  exact ⟨(h.sheet z).pos,by linarith only [cap,(h.sheet z).pos]⟩

theorem CenteredPencil.rate (h : CenteredPencil u q₀ t₀ i ε κ w a b T X)
    (z : Angles) {v : Angles} {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset v y j) :
    speed κ (h.p z) (offset z y) = speed κ (h.p z) (v-z) := by
  have eq : offset z y = offset v y + (v-z) := by
    funext j
    simp only [offset,Pi.add_apply,Pi.sub_apply]
    ring
  rw [eq,speed_at_shift phase]

def Budget.timePrice (w : Budget) (i : Family) (ε : ℝ) :=
  256*(w.B₀+2)/(clockFactor i*ε)

theorem Budget.timePrice_pos (w : Budget) (i : Family) (he : 0 < ε) : 0 < w.timePrice i ε := by
  have hb := w.hB
  have hc := clockFactor_pos i
  unfold timePrice
  positivity

theorem Budget.time_support (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ : ℝ} {T : Angles → ℝ} {X : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T X),
        (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        ∀ z v : Angles, 0 ≤ T v - T z*speed κ (h.p z) (v-z) ∧
          T v - T z*speed κ (h.p z) (v-z) ≤ w.timePrice i ε * ‖v-z‖^2 := by
  filter_upwards [self_mem_nhdsWithin,w.angle_gap i] with ε he gap
  change 0 < ε at he
  intro P u q₀ a b t₀ κ T X h lo up z v
  refine ⟨sub_nonneg.mpr (h.supports.below z v),?_⟩
  let y := h.center z
  have center : y.val 0 ∈ Icc (a 0) (b 0) := ⟨y.property.1 0,y.property.2 0⟩
  obtain ⟨y',lab,phase⟩ := angle_label_at lo up center v
  have last := (h.sheet z).last
  rw [h.chart z,h.map z,h.time z] at last
  have fee := gap (h.trial z) (h.periodic z) lo up last y (h.zero z) (h.phase z) v y' lab phase
  have rate := h.rate z phase
  have unit : speed κ (h.p v) (offset v y') = 1 := center_speed phase y' (fun _ => rfl)
  have hz : 0 < speed κ (h.p z) (v-z) :=
    (by norm_num : (0:ℝ) < 1/2).trans_le
      (FullCover.torus_rate h.positive h.small (h.supports.size z) _).1
  have same := (h.sheet z).agree (h.sheet v) y' (rate.symm ▸ hz) (unit.symm ▸ zero_lt_one)
  rw [rate,unit] at same
  have ord : (h.sheet z).history.T * speed κ (h.p z) (v-z) ≤ (h.sheet v).history.T * 1 := by
    change (h.sheet z).T * _ ≤ (h.sheet v).T * 1
    rw [h.stop z,h.stop v,mul_one]
    exact h.supports.below z v
  have cmp := (same.compare hz zero_lt_one ord).1
  change clockFactor i*ε*((h.sheet v).T-(h.sheet z).T*speed κ (h.p z) (v-z)/1) ≤
    (h.sheet z).G y' - (h.sheet v).G y' at cmp
  rw [h.stop z,h.stop v,div_one] at cmp
  unfold timePrice
  rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos (clockFactor_pos i) he),mul_comm _ (clockFactor i*ε)]
  exact cmp.trans ((sub_le_self _ ((h.sheet v).last.nonneg y')).trans fee)

/-- First derivative in both angular variables, with a uniform slope
bound across both seams. The Lipschitz constant for this derivative
is at this stage only the unweighted one from the raw second jet. -/
theorem Budget.time_c1 (w : Budget) (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
        {a b : Strip.Point 2} {t₀ κ : ℝ} {T : Angles → ℝ} {X : Angles → Point}
        (h : CenteredPencil u q₀ t₀ i ε κ w a b T X),
        (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
        ContDiff ℝ 1 T ∧
        (∀ z, HasFDerivAt T (T z • angleRow (h.p z)) z) ∧
        (∀ z, ‖fderiv ℝ T z‖ ≤ 4*κ*ε^50) ∧
        ∀ z v, ‖fderiv ℝ T z - fderiv ℝ T v‖ ≤
          6*(w.timePrice i ε+4*κ*ε^50)*‖v-z‖ := by
  filter_upwards [self_mem_nhdsWithin,w.time_support i] with ε he support
  change 0 < ε at he
  intro P u q₀ a b t₀ κ T X h lo up
  have hk := h.positive
  have fee := w.timePrice_pos i he
  let K := w.timePrice i ε+4*κ*ε^50
  let L := fun z => T z • angleRow (h.p z)
  have price (z v) : |T v - T z - L z (v-z)| ≤ K*‖v-z‖^2 := by
    have step := support h lo up z v
    have rest := speed_tangent (h.supports.size z) (v-z)
    have estimate := mul_le_mul_of_nonneg_left rest (h.duration z).1.le
    have gap := mul_le_mul_of_nonneg_right (h.duration z).2
      (show 0 ≤ 2*κ*‖v-z‖^2 by positivity)
    have control : |T z*(speed κ (h.p z) (v-z) - 1 - angleRow (h.p z) (v-z))| ≤
        2*ε^50*(2*κ*‖v-z‖^2) := by
      rw [abs_mul,abs_of_pos (h.duration z).1]
      exact estimate.trans gap
    change |T v-T z-T z*angleRow (h.p z) (v-z)| ≤ _
    unfold K
    rw [abs_le]
    constructor <;> linarith only [step.1,step.2,(abs_le.mp control).1,(abs_le.mp control).2]
  obtain ⟨smooth,der,lip⟩ := quadratic_c1 (K := K) (by unfold K; positivity) price
  refine ⟨smooth,der,?_,lip⟩
  intro z
  rw [(der z).fderiv]
  unfold L
  refine (norm_smul_le (T z) (angleRow (h.p z))).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (h.duration z).1]
  have cap := (angleRow_bound (h.p z)).trans
    (mul_le_mul_of_nonneg_left (h.supports.size z) (by norm_num))
  exact (mul_le_mul (h.duration z).2 cap (norm_nonneg _) (by positivity)).trans_eq (by ring)

#print axioms Budget.time_support
#print axioms Budget.time_c1
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
