import MHDFourCusp.CubeTrace
import FiberMinimum

/-!
# Uniform constants in the signed trace on a closed label interval

All estimates here hold on the indicated interval. In particular the
size of the inverse interval does not depend on a continuity modulus
of the last derivative at the contact label.
-/

set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.CubeTrace
open Set Cusp.SimpleWave
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X J J₁ J₂ J₃ : ℝ → ℝ} {Z Z₁ : ℝ → E} {r B L H k ε : ℝ}

/-- One integration on the full segment. -/
theorem integrate_bound {f f' : ℝ → E} (n : ℕ) (hB : 0 ≤ B) (hf : f 0 = 0)
    (hd : ∀ x ∈ Icc (-r) r, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Icc (-r) r, ‖f' x‖ ≤ B * |x|^n) :
    ∀ x ∈ Icc (-r) r, ‖f x‖ ≤ B * |x|^(n+1) := by
  intro x hx
  let D := Metric.closedBall (0:ℝ) |x|
  have dom (y) (hy : y ∈ D) : |y| ≤ |x| := by
    simpa only [Real.dist_eq,sub_zero] using Metric.mem_closedBall.mp hy
  have sub : D ⊆ Icc (-r) r := fun y hy =>
    abs_le.mp ((dom y hy).trans (abs_le.mpr hx))
  have bound (y) (hy : y ∈ D) : ‖deriv f y‖ ≤ B * |x|^n := by
    rw [(hd y (sub hy)).deriv]
    exact (hb y (sub hy)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (dom y hy) n) hB)
  have m : x ∈ D := Metric.mem_closedBall.mpr (by simp [Real.dist_eq])
  have diff := (convex_closedBall (0:ℝ) |x|).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hd y (sub hy)).differentiableAt) bound
    (Metric.mem_closedBall_self (abs_nonneg _)) m
  simpa only [hf,sub_zero,Real.norm_eq_abs,mul_assoc,← pow_succ] using diff

/-- A quartic estimate for the cubic inverse problem, with the measured
bound on the third derivative of the spacing. -/
theorem position_bound (hB : 0 ≤ B) (hz : J 0 = 0) (hs : J₁ 0 = 0)
    (hx : ∀ x ∈ Icc (-r) r, HasDerivAt X (J x) x)
    (hj : ∀ x ∈ Icc (-r) r, HasDerivAt J (J₁ x) x)
    (h₁ : ∀ x ∈ Icc (-r) r, HasDerivAt J₁ (J₂ x) x)
    (h₂ : ∀ x ∈ Icc (-r) r, HasDerivAt J₂ (J₃ x) x)
    (hb : ∀ x ∈ Icc (-r) r, |J₃ x| ≤ B) :
    ∀ x ∈ Icc (-r) r, |X x - X 0 - J₂ 0/6*x^3| ≤ B * |x|^4 := by
  let A := J₂ 0
  let g₃ := fun x => J₂ x - A
  let g₂ := fun x => J₁ x - A*x
  let g₁ := fun x => J x - A/2*x^2
  let g := fun x => X x - X 0 - A/6*x^3
  have d₃ (x) (a : x ∈ Icc (-r) r) : HasDerivAt g₃ (J₃ x) x :=
    (h₂ x a).sub_const _
  have d₂ (x) (a : x ∈ Icc (-r) r) : HasDerivAt g₂ (g₃ x) x := by
    simpa only [g₂,g₃,mul_one] using (h₁ x a).sub ((hasDerivAt_id' x).const_mul A)
  have d₁ (x) (a : x ∈ Icc (-r) r) : HasDerivAt g₁ (g₂ x) x := by
    convert (hj x a).sub (((hasDerivAt_id' x).pow 2).const_mul (A/2)) using 1
    unfold g₂
    norm_num
    ring
  have d (x) (a : x ∈ Icc (-r) r) : HasDerivAt g (g₁ x) x := by
    convert ((hx x a).sub_const (X 0)).sub (((hasDerivAt_id' x).pow 3).const_mul (A/6)) using 1
    unfold g₁
    norm_num
    ring
  have h₃ := integrate_bound 0 hB (by simp [g₃,A]) d₃ (fun x a => by
    simpa only [Real.norm_eq_abs,pow_zero,mul_one] using hb x a)
  have h₂' := integrate_bound 1 hB (by simp [g₂,hs]) d₂ h₃
  have h₁' := integrate_bound 2 hB (by simp [g₁,hz]) d₁ h₂'
  simpa only [Real.norm_eq_abs] using integrate_bound 3 hB (by simp [g]) d h₁'

theorem state_bound (hL : 0 ≤ L) (hd : ∀ x ∈ Icc (-r) r, HasDerivAt Z (Z₁ x) x)
    (hb : ∀ x ∈ Icc (-r) r, ‖Z₁ x - Z₁ 0‖ ≤ L*|x|) :
    ∀ x ∈ Icc (-r) r, ‖Z x - Z 0 - x • Z₁ 0‖ ≤ L*|x|^2 := by
  let f := fun x => Z x - Z 0 - x • Z₁ 0
  have diff (x) (a : x ∈ Icc (-r) r) : HasDerivAt f (Z₁ x - Z₁ 0) x := by
    have hs := (hasDerivAt_id' x).smul_const (Z₁ 0)
    rw [one_smul] at hs
    exact ((hd x a).sub_const (Z 0)).sub hs
  exact integrate_bound 1 hL (by simp [f]) diff (fun x a => by simpa only [pow_one] using hb x a)

/-- The lower bound on the second derivative gives a cubic separation
between any two labels, including labels straddling the critical one. -/
theorem terminal_labels (hr : 0 < r) (hk : 0 < k)
    (hx : ∀ x ∈ Icc (-r) r, HasDerivAt X (J x) x)
    (hj : ∀ x ∈ Icc (-r) r, k/2*x^2 ≤ J x) :
    StrictMonoOn X (Icc (-r) r) ∧
    (∀ x ∈ Icc (-r) r, k/6*|x|^3 ≤ |X x-X 0|) ∧
    ∀ z, |z-X 0| < k/6*r^3 → ∃ x ∈ Ioo (-r) r, X x = z := by
  have ht := div_pos hk (by norm_num : (0:ℝ) < 6)
  have mid : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
  let f := fun x => X x - k/6*x^3
  have d (x) (a : x ∈ Icc (-r) r) : HasDerivAt f (J x - k/2*x^2) x := by
    convert (hx x a).sub (((hasDerivAt_id' x).pow 3).const_mul (k/6)) using 1
    norm_num
    ring
  have mono : MonotoneOn f (Icc (-r) r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x a => (d x a).continuousAt.continuousWithinAt)
      (fun x a => (d x (interior_subset a)).differentiableAt.differentiableWithinAt) ?_
    intro x a
    rw [(d x (interior_subset a)).deriv]
    exact sub_nonneg.mpr (hj _ (interior_subset a))
  have strict : StrictMonoOn X (Icc (-r) r) := by
    intro x ax y ay lt
    have cmp := mono ax ay lt.le
    unfold f at cmp
    linarith only [cmp,mul_lt_mul_of_pos_left ((show Odd 3 by decide).strictMono_pow lt) ht]
  refine ⟨strict,?_,?_⟩
  · intro x a
    rcases le_total 0 x with h|h
    · have cmp := mono mid a h
      unfold f at cmp
      rw [abs_of_nonneg h]
      exact le_trans (by linarith only [cmp]) (le_abs_self _)
    · have cmp := mono a mid h
      unfold f at cmp
      rw [abs_of_nonpos h]
      exact le_trans (by linarith only [cmp]) (neg_le_abs _)
  intro z hz
  have lr := neg_le_self hr.le
  have low := mono (left_mem_Icc.mpr lr) mid mid.1
  have high := mono mid (right_mem_Icc.mpr lr) mid.2
  unfold f at low high
  have left : X (-r) < z := by linarith only [low,(abs_lt.mp hz).1]
  have right : z < X r := by linarith only [high,(abs_lt.mp hz).2]
  have cont : ContinuousOn X (Icc (-r) r) :=
    fun x a => (hx x a).continuousAt.continuousWithinAt
  obtain ⟨x,a,eq⟩ := intermediate_value_Icc lr cont ⟨left.le,right.le⟩
  refine ⟨x,⟨lt_of_le_of_ne a.1 ?_,lt_of_le_of_ne a.2 ?_⟩,eq⟩
  · intro e
    exact left.ne ((congrArg X e).trans eq)
  · intro e
    exact right.ne (eq.symm.trans (congrArg X e))

def traceCost (k B L H : ℝ) := (L + 2*B/(k/6)*H)/(k/6)^(2/3:ℝ)

/-- The inverse constant is chosen before ε. The estimate includes the
critical point as well as the positive and negative real branches. -/
theorem scaled_remainder {c x z : ℝ} {u v : E}
    (he : 0 < ε) (hk : 0 < k) (hB : 0 ≤ B) (hL : 0 ≤ L) (hH : 0 ≤ H)
    (hc : k/6 ≤ c) (hv : ‖v‖ ≤ H*ε)
    (hx : k/6*|x|^3 ≤ |z|) (hpos : |z-c*x^3| ≤ B*|x|^4)
    (hu : ‖u - x • v‖ ≤ L*ε*|x|^2) :
    ‖u - signedRealCubeRoot (z/c) • v‖ ≤ traceCost k B L H * ε * |z|^(2/3:ℝ) := by
  have h := div_pos hk (by norm_num : (0:ℝ) < 6)
  have cp := h.trans_le hc
  let y := signedRealCubeRoot (z/c)
  have eq : c*y^3 = z := by unfold y; rw [cube,mul_div_cancel₀ _ cp.ne']
  have e : |x-y| ≤ (2*B/(k/6))*|x|^2 := by
    by_cases a : x = 0
    · subst x
      have zero : z = 0 := by simpa using hpos
      simp [y,zero,signedRealCubeRoot]
    exact (inverse_error cp a (M := B) (y := y) (by rw [eq]; exact hpos)).trans
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) h hc)
        (sq_nonneg _))
  have sq : (k/6)^(2/3:ℝ) * |x|^2 ≤ |z|^(2/3:ℝ) := by
    have t := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0:ℝ) ≤ 2/3)
    rw [Real.mul_rpow h.le (by positivity),← Real.rpow_natCast_mul (abs_nonneg _)] at t
    norm_num at t
    simpa only [sq_abs] using t
  let D := 2*B/(k/6)
  have hD : 0 ≤ D := by unfold D; positivity
  have hp := norm_sub_le_norm_sub_add_norm_sub u (x • v) (y • v)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs] at hp
  refine (hp.trans (add_le_add hu (mul_le_mul e hv (norm_nonneg _) (by positivity)))).trans ?_
  unfold traceCost
  calc
    _ = ((L + D*H)/(k/6)^(2/3:ℝ) * ε) * ((k/6)^(2/3:ℝ) * |x|^2) := by
      unfold D
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left sq (by positivity)

#print axioms terminal_labels
#print axioms scaled_remainder
end MHDFourCusp.CubeTrace
end
