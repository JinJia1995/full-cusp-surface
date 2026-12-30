import MHDFourCusp.PlaneFlow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Interpolation of spacelike graphs

The graph restart uses the first seven derivatives of the height.
Flat tails reduce their bounds to a compact interval. They also reduce
the range of the height to the image of the same interval, even if the
two tails have different heights. The interpolation therefore has a
uniform upper bound on its rate of advance.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology
open PlaneFlow (Slope)
open scoped ContDiff

structure Paths (P : ℝ → ℝ → ℝ) (D L M : ℝ) : Prop where
  smooth : ∀ s ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (P s)
  slope : ∀ s ∈ Icc (0:ℝ) 1, Slope (P s)
  flat : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, D ≤ |x| → deriv (P s) x = 0
  jets : ∀ s ∈ Icc (0:ℝ) 1, ∀ k : ℕ, k ≤ 6 → ∀ x, |iteratedDeriv (k+1) (P s) x| ≤ L
  positive : ∀ s ∈ Icc (0:ℝ) 1, ∀ x, 0 < P s x
  growth : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, s ≤ t → ∀ x, P t x - P s x ≤ M * (t-s)

variable {R S : ℝ → ℝ} {P : ℝ → ℝ → ℝ} {D L M s t a : ℝ}

theorem deriv_bound (h : Slope R) (x : ℝ) : |deriv R x| ≤ 1/2 := by
  have hl : LipschitzWith (1/2) R := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro z w
    rw [Real.dist_eq,Real.dist_eq]
    norm_num
    exact abs_sub_le_iff.mpr ⟨h z w,(abs_sub_comm w z) ▸ h w z⟩
  simpa using norm_deriv_le_of_lipschitz (x₀ := x) hl

theorem Paths.deriv_bound (h : Paths P D L M) (hs : s ∈ Icc (0:ℝ) 1) (x : ℝ) :
    |deriv (P s) x| ≤ 1/2 :=
  Regional.deriv_bound (h.slope s hs) x

def interpolate (R S : ℝ → ℝ) (s x : ℝ) := R x + s * (S x - R x)

@[simp] theorem interpolate_zero (R S : ℝ → ℝ) : interpolate R S 0 = R := by
  funext x
  simp [interpolate]

@[simp] theorem interpolate_one (R S : ℝ → ℝ) : interpolate R S 1 = S := by
  funext x
  simp [interpolate]

theorem interpolate_eq (R S : ℝ → ℝ) (s x : ℝ) :
    interpolate R S s x = (1-s) * R x + s * S x := by
  unfold interpolate
  ring

theorem interpolate_mono (h : ∀ x, R x ≤ S x) (hst : s ≤ t) (x : ℝ) :
    interpolate R S s x ≤ interpolate R S t x :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right hst (sub_nonneg.mpr (h x)))

theorem interpolate_le (h : ∀ x, R x ≤ S x) (hs : s ≤ 1) (x : ℝ) :
    interpolate R S s x ≤ S x := by
  simpa using interpolate_mono h hs x

theorem interpolate_jet (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S) (k : ℕ) (s x : ℝ) :
    iteratedDeriv k (interpolate R S s) x =
      (1-s) * iteratedDeriv k R x + s * iteratedDeriv k S x := by
  have he : interpolate R S s = (fun y => (1-s) * R y) + (fun y => s * S y) :=
    funext (interpolate_eq R S s)
  have hr := (contDiff_infty.mp hR k).contDiffAt (x := x)
  have hs := (contDiff_infty.mp hS k).contDiffAt (x := x)
  rw [he,iteratedDeriv_add (contDiffAt_const.mul hr) (contDiffAt_const.mul hs),
    iteratedDeriv_const_mul hr,iteratedDeriv_const_mul hs]

/-- An exterior constant prescribed by the roof construction gives a
flat derivative on a slightly smaller exterior, without a boundary argument. -/
theorem deriv_flat_of_tail (h : ∀ x, D ≤ |x| → R x = a) (x : ℝ)
    (hx : D + 1 ≤ |x|) : deriv R x = 0 := by
  have he : R =ᶠ[𝓝 x] fun _ => a := by
    have hx' := (lt_add_one D).trans_le hx
    filter_upwards [(isOpen_lt continuous_const continuous_id.abs).eventually_mem hx'] with y hy
    exact h y (le_of_lt hy)
  rw [he.deriv_eq,deriv_const']

/-- A compact interval contains representatives of all height values. -/
theorem compact_height_range (hR : ContDiff ℝ ∞ R)
    (flat : ∀ x, D ≤ |x| → deriv R x = 0) : IsCompact (range R) := by
  have same {A : Set ℝ} (hc : Convex ℝ A) (ha : ∀ z ∈ A, D ≤ |z|)
      {x y : ℝ} (hx : x ∈ A) (hy : y ∈ A) : R x = R y := by
    have he := hc.norm_image_sub_le_of_norm_deriv_le
      (fun z _ => hR.differentiable (by simp) z) (C := 0)
      (fun z hz => by rw [flat z (ha z hz),norm_zero]) hy hx
    rw [zero_mul] at he
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm he (norm_nonneg _)))
  have hd := le_abs_self D
  have hn := neg_le_self (abs_nonneg D)
  have eq : range R = R '' Icc (-|D|) |D| := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    by_cases hr : |D| ≤ x
    · exact ⟨|D|,⟨hn,le_rfl⟩,same (convex_Ici |D|) (fun y hy =>
        hd.trans ((show |D| ≤ y from hy).trans (le_abs_self y))) (mem_Ici.mpr le_rfl) hr⟩
    by_cases hl : x ≤ -|D|
    · exact ⟨-|D|,⟨le_rfl,hn⟩,same (convex_Iic (-|D|)) (fun y hy =>
        hd.trans ((show |D| ≤ -y by linarith [show y ≤ -|D| from hy]).trans (neg_le_abs y))) (mem_Iic.mpr le_rfl) hl⟩
    exact ⟨x,⟨le_of_not_ge hl,le_of_not_ge hr⟩,rfl⟩
  rw [eq]
  exact isCompact_Icc.image hR.continuous

private theorem flat_jet_compact (flat : ∀ x, D ≤ |x| → deriv R x = 0) (k : ℕ) :
    HasCompactSupport (iteratedDeriv (k+1) R) := by
  have out (n : ℕ) (x : ℝ) (hx : D < |x|) : iteratedDeriv (n+1) R x = 0 := by
    induction n generalizing x with
    | zero => rw [iteratedDeriv_one]; exact flat x hx.le
    | succ n ih =>
      have he : iteratedDeriv (n+1) R =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_id.abs).eventually_mem hx] with y hy
        exact ih y hy
      rw [iteratedDeriv_succ,he.deriv_eq,deriv_const']
  exact HasCompactSupport.intro (isCompact_Icc (a := -D) (b := D)) fun x hx =>
    out k x (lt_of_not_ge fun h => hx (abs_le.mp h))

/-- One constant controls all seven positive-order derivatives. -/
theorem flat_jet_bound (hR : ContDiff ℝ ∞ R) (flat : ∀ x, D ≤ |x| → deriv R x = 0) :
    ∃ B > (0 : ℝ), ∀ k : ℕ, k ≤ 6 → ∀ x, |iteratedDeriv (k+1) R x| ≤ B := by
  choose C hc using fun k : ℕ => (flat_jet_compact flat k).exists_bound_of_continuous
    ((contDiff_infty.mp hR (k+1)).continuous_iteratedDeriv (k+1) le_rfl)
  refine ⟨1 + ∑ k ∈ Finset.range 7, |C k|,by positivity,?_⟩
  intro k hk x
  rw [← Real.norm_eq_abs]
  exact (hc k x).trans ((le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |C i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (by omega : k < 7))).trans
    (le_add_of_nonneg_left zero_le_one)))

/-- Interpolation preserves both the slope bound and the common jet bound. -/
theorem paths_interpolate (hR : ContDiff ℝ ∞ R) (hS : ContDiff ℝ ∞ S)
    (rSlope : Slope R) (sSlope : Slope S)
    (rFlat : ∀ x, D ≤ |x| → deriv R x = 0) (sFlat : ∀ x, D ≤ |x| → deriv S x = 0)
    (rPos : ∀ x, 0 < R x) (sPos : ∀ x, 0 < S x) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ Paths (interpolate R S) D L M := by
  obtain ⟨A,hA,h₁⟩ := flat_jet_bound hR rFlat
  obtain ⟨B,_,h₂⟩ := flat_jet_bound hS sFlat
  obtain ⟨C,hC⟩ := (compact_height_range hS sFlat).bddAbove
  refine ⟨max A B,max 1 C,hA.trans_le (le_max_left _ _),
    zero_lt_one.trans_le (le_max_left _ _),?_⟩
  constructor
  · intro s _
    exact hR.add (contDiff_const.mul (hS.sub hR))
  · intro s hs x y
    rw [interpolate_eq,interpolate_eq]
    linarith only [mul_le_mul_of_nonneg_left (rSlope x y) (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left (sSlope x y) hs.1]
  · intro s _ x hx
    rw [← iteratedDeriv_one,interpolate_jet hR hS,iteratedDeriv_one,iteratedDeriv_one,
      rFlat x hx,sFlat x hx,mul_zero,mul_zero,add_zero]
  · intro s hs k hk x
    rw [interpolate_jet hR hS]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs.2),abs_of_nonneg hs.1]
    have ha := (h₁ k hk x).trans (le_max_left A B)
    have hb := (h₂ k hk x).trans (le_max_right A B)
    linarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hb hs.1]
  · intro s hs x
    rw [interpolate_eq]
    rcases hs.1.eq_or_lt with he | hs'
    · rw [← he,sub_zero,one_mul,zero_mul,add_zero]
      exact rPos x
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (rPos x).le)
        (mul_pos hs' (sPos x))
  · intro s _ t _ hst x
    have h : S x - R x ≤ max 1 C := (sub_le_self _ (rPos x).le).trans
      ((hC (mem_range_self x)).trans (le_max_right 1 C))
    unfold interpolate
    linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hst)]

theorem paths_from_constant (hS : ContDiff ℝ ∞ S) (sSlope : Slope S)
    (sFlat : ∀ x, D ≤ |x| → deriv S x = 0) (ha : 0 < a) (h : ∀ x, a ≤ S x) :
    ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ Paths (interpolate (fun _ => a) S) D L M := by
  refine paths_interpolate contDiff_const hS ?_ sSlope ?_ sFlat (fun _ => ha)
    (fun x => ha.trans_le (h x))
  · intro x y
    rw [sub_self]
    positivity
  · intro x _
    simp

/-- The initial constant can be taken below any prescribed positive time. -/
theorem paths_small_constant (hS : ContDiff ℝ ∞ S) (sSlope : Slope S)
    (sFlat : ∀ x, D ≤ |x| → deriv S x = 0) (sPos : ∀ x, 0 < S x)
    {c : ℝ} (hc : 0 < c) :
    ∃ a ∈ Ioo (0:ℝ) c, (∀ x, a ≤ S x) ∧
      ∃ L M : ℝ, 0 < L ∧ 0 < M ∧ Paths (interpolate (fun _ => a) S) D L M := by
  obtain ⟨v,⟨x,rfl⟩,hmin⟩ := (compact_height_range hS sFlat).exists_isMinOn
    (range_nonempty S) continuousOn_id
  let a := min (c/2) (S x)
  have ha : 0 < a := lt_min (half_pos hc) (sPos x)
  have h (y : ℝ) : a ≤ S y := (min_le_right _ _).trans (hmin (mem_range_self y))
  exact ⟨a,⟨ha,(min_le_left _ _).trans_lt (half_lt_self hc)⟩,h,
    paths_from_constant hS sSlope sFlat ha h⟩

end MHDFourCusp.Regional
end
