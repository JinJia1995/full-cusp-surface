import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The two-sided physical trace at a cubic critical point

Write d = a - b and let y be the real cube root of (x - X b)/c.
The factor multiplying d - y in the difference of cubes is at least
d²/2. Thus a fourth-order error in X gives a second-order error in
the inverse label. The same estimate controls the state after its
linear term has been removed.

The proof only uses a local chart. The physical field can be assigned
any value at the singular point.
-/

set_option autoImplicit false
namespace MHDFourCusp.CubeTrace
open Set Filter Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X : ℝ → ℝ} {I : Set ℝ} {Z U : ℝ → E} {a b c d x y M L : ℝ}

/-- Real on both sides of zero. -/
def signedRealCubeRoot (x : ℝ) : ℝ :=
  if x < 0 then -((-x) ^ (1/3 : ℝ)) else x ^ (1/3 : ℝ)

@[simp] theorem cube (x : ℝ) : signedRealCubeRoot x ^ 3 = x := by
  have h (s : ℝ) (hs : 0 ≤ s) : (s ^ (1/3 : ℝ)) ^ 3 = s := by
    rw [←Real.rpow_mul_natCast hs]
    norm_num
  unfold signedRealCubeRoot
  split_ifs with hx
  · rw [(show Odd 3 by decide).neg_pow,h _ (neg_nonneg.mpr hx.le),neg_neg]
  · exact h x (le_of_not_gt hx)

theorem root_unique (h : y^3 = x) : y = signedRealCubeRoot x :=
  (show Odd 3 by decide).pow_inj.mp (h.trans (cube x).symm)

theorem square (x : ℝ) : signedRealCubeRoot x ^ 2 = |x| ^ (2/3 : ℝ) := by
  have h (s : ℝ) (hs : 0 ≤ s) : (s ^ (1/3 : ℝ)) ^ 2 = s ^ (2/3 : ℝ) := by
    rw [←Real.rpow_mul_natCast hs]
    norm_num
  unfold signedRealCubeRoot
  split_ifs with hx
  · rw [neg_sq,abs_of_neg hx]; exact h _ (neg_nonneg.mpr hx.le)
  · rw [abs_of_nonneg (le_of_not_gt hx)]; exact h _ (le_of_not_gt hx)

/-- The coefficient is uniform even when the two increments have
opposite signs. -/
theorem inverse_error (hc : 0 < c) (hd : d ≠ 0)
    (he : |c*y^3 - c*d^3| ≤ M*|d|^4) :
    |d-y| ≤ (2*M/c)*|d|^2 := by
  have hp := sq_pos_of_ne_zero hd
  have hq : d^2/2 ≤ d^2+d*y+y^2 := by
    nlinarith [sq_nonneg (d+y),sq_nonneg y]
  have hh : |c*y^3 - c*d^3| = c * |d-y| * (d^2+d*y+y^2) := by
    rw [abs_sub_comm,show c*d^3-c*y^3 = c * (d-y) * (d^2+d*y+y^2) by ring,
      abs_mul,abs_mul,abs_of_pos hc,abs_of_nonneg ((half_pos hp).le.trans hq)]
  rw [hh] at he
  apply le_of_mul_le_mul_left _ (mul_pos hc (half_pos hp))
  calc
    _ = c * |d-y| * (d^2/2) := by ring
    _ ≤ c * |d-y| * (d^2+d*y+y^2) :=
      mul_le_mul_of_nonneg_left hq (mul_nonneg hc.le (abs_nonneg _))
    _ ≤ M*|d|^4 := he
    _ = _ := by
      rw [show |d|^4 = (|d|^2)^2 by ring,sq_abs]
      field_simp
      ring

private theorem comparison (he : |d-y| ≤ L * |d|^2) (hs : L * |d| ≤ 1/2) :
    |d|^2 ≤ 4*y^2 := by
  have h₀ := mul_le_mul_of_nonneg_right hs (abs_nonneg d)
  have h₁ := abs_sub_le d y 0
  rw [sub_zero,sub_zero] at h₁
  have h₂ : |d| ≤ 2*|y| := by linarith
  exact (pow_le_pow_left₀ (abs_nonneg _) h₂ 2).trans_eq (by rw [mul_pow,sq_abs]; norm_num)

/-- Every sufficiently close physical point has a unique label in the
given interval. The label can also be required to lie in an arbitrary
prescribed neighborhood of b. -/
theorem labels {P : ℝ → Prop} (hi : I ∈ 𝓝 b) (hx : ContinuousOn X I)
    (hm : StrictMonoOn X I) (hp : ∀ᶠ a in 𝓝 b, P a) :
    ∀ᶠ x in 𝓝 (X b), ∃ a ∈ I, X a = x ∧ P a ∧
      (∀ a' ∈ I, X a' = x → a' = a) ∧ (a < b ↔ x < X b) ∧ (b < a ↔ X b < x) := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hi hp)
  rw [Real.closedBall_eq_Icc] at hs
  have sub : Icc (b-r) (b+r) ⊆ I := fun _ ha => (hs ha).1
  have hl : b-r < b := sub_lt_self b hr
  have hu : b < b+r := lt_add_of_pos_right b hr
  have ho := hl.le.trans hu.le
  have hb := mem_of_mem_nhds hi
  have h₁ := hm (sub (left_mem_Icc.mpr ho)) hb hl
  have h₂ := hm hb (sub (right_mem_Icc.mpr ho)) hu
  filter_upwards [Ioo_mem_nhds h₁ h₂] with x he
  obtain ⟨a,ha,h⟩ := intermediate_value_Icc ho (hx.mono sub) (Ioo_subset_Icc_self he)
  subst x
  exact ⟨a,sub ha,rfl,(hs ha).2,fun _ ha' e => hm.injOn ha' (sub ha) e,
    (hm.lt_iff_lt (sub ha) hb).symm,(hm.lt_iff_lt hb (sub ha)).symm⟩

/-- A second-order bound follows from the C² germ alone. -/
theorem label_taylor (hz : ContDiffAt ℝ 2 Z b) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ a in 𝓝 b,
      ‖Z a - Z b - (a-b) • deriv Z b‖ ≤ L*|a-b|^2 := by
  have hd : ContDiffAt ℝ 1 (deriv Z) b :=
    (hz.fderiv_right (m := 1) (by decide)).clm_apply (contDiffAt_const (c := (1:ℝ)))
  obtain ⟨L,s,hs,hl⟩ := hd.exists_lipschitzOnWith
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hs (hz.eventually (by decide)))
  refine ⟨L,L.coe_nonneg,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds b hr] with a ha
  let B := Metric.closedBall b (dist a b)
  let f := fun y => Z y - Z b - (y-b) • deriv Z b
  have hB (y) (hy : y ∈ B) := hsub (Metric.closedBall_subset_closedBall
    (Metric.mem_closedBall.mp ha) hy)
  have hf (y) (hy : y ∈ B) : HasDerivAt f (deriv Z y - deriv Z b) y := by
    have hd' := ((hasDerivAt_id' y).sub_const b).smul_const (deriv Z b)
    rw [one_smul] at hd'
    exact (((show ContDiffAt ℝ 2 Z y from (hB y hy).2).differentiableAt (by decide)).hasDerivAt.sub_const _).sub hd'
  have bound (y) (hy : y ∈ B) : ‖deriv f y‖ ≤ (L:ℝ)*dist a b := by
    rw [(hf y hy).deriv,←dist_eq_norm]
    exact (hl.dist_le_mul y (hB y hy).1 b (mem_of_mem_nhds hs)).trans
      (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy) L.coe_nonneg)
  have he := (convex_closedBall b (dist a b)).norm_image_sub_le_of_norm_deriv_le
    (fun y hy => (hf y hy).differentiableAt) bound
    (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr (le_refl _))
  rw [show f b = 0 by simp [f],sub_zero,Real.dist_eq,Real.norm_eq_abs,mul_assoc,←pow_two] at he
  exact he

/-- Convert a quadratic error in the label increment to a two-thirds
power of the physical distance. -/
private theorem scale (hc : 0 < c) (hL : 0 ≤ L)
    (hd : |d|^2 ≤ 4 * signedRealCubeRoot (x/c)^2) :
    L*|d|^2 ≤ (4*L/c^(2/3:ℝ))*|x|^(2/3:ℝ) := by
  refine (mul_le_mul_of_nonneg_left hd hL).trans_eq ?_
  rw [square,abs_div,abs_of_pos hc,Real.div_rpow (abs_nonneg _) hc.le]
  ring

private theorem residual {u v : E} (ht : ‖u - d • v‖ ≤ L*|d|^2)
    (he : |d-y| ≤ M*|d|^2) :
    ‖u - y • v‖ ≤ (L + M*‖v‖)*|d|^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub u (d • v) (y • v)).trans ?_
  rw [←sub_smul,norm_smul,Real.norm_eq_abs]
  exact (add_le_add ht (mul_le_mul_of_nonneg_right he (norm_nonneg v))).trans_eq (by ring)

/-- The inverse estimate and the physical trace refer to the same
label. In particular a point on the left of the cusp is reached from
the left in label space, and likewise on the right. -/
def Expansion (I : Set ℝ) (X : ℝ → ℝ) (U : ℝ → E) (b c K : ℝ) (z v : E) (x : ℝ) :=
  (∃ a ∈ I, X a = x ∧ a ≠ b ∧ (∀ a' ∈ I, X a' = x → a' = a) ∧
    (a < b ↔ x < X b) ∧ (b < a ↔ X b < x) ∧
    |a-b-signedRealCubeRoot ((x-X b)/c)| ≤ K*|x-X b|^(2/3:ℝ)) ∧
  ‖U x - z - signedRealCubeRoot ((x-X b)/c) • v‖ ≤ K*|x-X b|^(2/3:ℝ)

/-- If only the quadratic bound for the state is available, no smooth
extension of the state through the critical label is required. -/
theorem of_quadratic {z v : E} (hi : I ∈ 𝓝 b) (hx : ContinuousOn X I)
    (hm : StrictMonoOn X I) (hc : 0 < c) (hM : 0 ≤ M)
    (he : ∀ᶠ a in 𝓝 b, |X a - X b - c*(a-b)^3| ≤ M*|a-b|^4)
    (hL : 0 ≤ L) (ht : ∀ᶠ a in 𝓝[≠] b, ‖U (X a) - z - (a-b) • v‖ ≤ L*|a-b|^2) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝[≠] (X b), Expansion I X U b c K z v x := by
  let D := 2*M/c
  have hD : 0 ≤ D := by unfold D; positivity
  let K := 1 + max (4*D/c^(2/3:ℝ)) (4*(L+D*‖v‖)/c^(2/3:ℝ))
  have hk₁ : 4*D/c^(2/3:ℝ) ≤ K :=
    (le_max_left _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hk₂ : 4*(L+D*‖v‖)/c^(2/3:ℝ) ≤ K :=
    (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)
  have hn : ∀ᶠ a in 𝓝 b, D*|a-b| < 1/2 :=
    (show ContinuousAt (fun a => D*|a-b|) b by fun_prop).eventually
      (gt_mem_nhds (show D*|b-b| < 1/2 by norm_num))
  have hp := he.and (hn.and (eventually_nhdsWithin_iff.mp ht))
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [(labels hi hx hm hp).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
    with x h hne
  obtain ⟨a,ha,hx',⟨hr,hs,ht'⟩,hu,hl,hg⟩ := h
  subst x
  have hab : a ≠ b := fun e => hne (congrArg X e)
  let y := signedRealCubeRoot ((X a-X b)/c)
  have hy : c*y^3 = X a-X b := by
    unfold y
    rw [cube,mul_div_cancel₀ _ hc.ne']
  have hi' : |a-b-y| ≤ D*|a-b|^2 :=
    inverse_error hc (sub_ne_zero.mpr hab) (by rw [hy]; exact hr)
  have hd := comparison hi' hs.le
  have hn' : 0 ≤ |X a-X b|^(2/3:ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  refine ⟨⟨a,ha,rfl,hab,hu,hl,hg,?_⟩,?_⟩
  · exact hi'.trans ((scale hc hD hd).trans (mul_le_mul_of_nonneg_right hk₁ hn'))
  · have hq := residual (ht' hab) hi'
    exact hq.trans ((scale hc (by positivity) hd).trans (mul_le_mul_of_nonneg_right hk₂ hn'))

/-- The two-sided expansion for a C² state along the label curve. The
statement applies in particular to `E = MHD.State`. -/
theorem trace (hi : I ∈ 𝓝 b) (hx : ContinuousOn X I) (hm : StrictMonoOn X I)
    (hc : 0 < c) (hM : 0 ≤ M)
    (he : ∀ᶠ a in 𝓝 b, |X a - X b - c*(a-b)^3| ≤ M*|a-b|^4)
    (hz : ContDiffAt ℝ 2 Z b) (hu : ∀ᶠ a in 𝓝[≠] b, U (X a) = Z a) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝[≠] (X b), Expansion I X U b c K (Z b) (deriv Z b) x := by
  obtain ⟨L,hL,ht⟩ := label_taylor hz
  apply of_quadratic hi hx hm hc hM he hL
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,hu] with a ha h
  rwa [h]

theorem estimate (hi : I ∈ 𝓝 b) (hx : ContinuousOn X I) (hm : StrictMonoOn X I)
    (hc : 0 < c) (hM : 0 ≤ M)
    (he : ∀ᶠ a in 𝓝 b, |X a - X b - c*(a-b)^3| ≤ M*|a-b|^4)
    (hz : ContDiffAt ℝ 2 Z b) (hu : ∀ᶠ a in 𝓝[≠] b, U (X a) = Z a) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝[≠] (X b), (∃! a, a ∈ I ∧ X a = x) ∧
      ‖U x - Z b - signedRealCubeRoot ((x-X b)/c) • deriv Z b‖ ≤ K*|x-X b|^(2/3:ℝ) := by
  obtain ⟨K,hK,hh⟩ := trace hi hx hm hc hM he hz hu
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with x h
  obtain ⟨a,ha,hx',_,hunique,_⟩ := h.1
  exact ⟨⟨a,⟨ha,hx'⟩,fun y h' => hunique y h'.1 h'.2⟩,h.2⟩

end
end MHDFourCusp.CubeTrace
