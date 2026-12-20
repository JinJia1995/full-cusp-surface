import ConeBox
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-!
# The two outer branches of a plane characteristic map

The first zero occurs at one label only. We remove a fixed open
interval around that label. The characteristic derivative on the
remaining rays and the secant across the removed interval then
have a common positive lower bound for a short time past compression.
The secant also gives a single inverse estimate across the two rays.
-/
namespace Cusp.SimpleWave
open Set Filter Plane
open scoped ContDiff Topology
noncomputable section

variable {w : ℝ → ℝ} {T x₀ l r t c : ℝ}

/-- Only the first derivative of the speed occurs in the exterior argument. -/
theorem plane_slope (hw : Differentiable ℝ w) (t x : ℝ) :
    HasDerivAt (X w t) (1 + t * deriv w x) x :=
  (hasDerivAt_id' x).add ((hw x).hasDerivAt.const_mul t)

theorem terminal_gap (hw : Differentiable ℝ w)
    (ht : 0 < T) (hz : 1 + T * deriv w x₀ = 0)
    (hmin : ∀ x, x ≠ x₀ → deriv w x₀ < deriv w x)
    (hl : l < x₀) (hr : x₀ < r) :
    X w T l < X w T r := by
  have hc : Continuous (X w T) :=
    continuous_iff_continuousAt.mpr fun x => (plane_slope hw T x).continuousAt
  have hp (x : ℝ) (hx : x ≠ x₀) : 0 < deriv (X w T) x := by
    rw [(plane_slope hw T x).deriv]
    linarith only [hz,mul_lt_mul_of_pos_left (hmin x hx) ht]
  have left : StrictMonoOn (X w T) (Iic x₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Iic x₀) hc.continuousOn
    rw [interior_Iic]
    exact fun x hx => hp x (ne_of_lt hx)
  have right : StrictMonoOn (X w T) (Ici x₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici x₀) hc.continuousOn
    rw [interior_Ici]
    exact fun x hx => hp x (ne_of_gt hx)
  exact (left hl.le (show x₀ ≤ x₀ from le_rfl) hl).trans (right (show x₀ ≤ x₀ from le_rfl) hr.le hr)

/-- The first derivative is zero on the tails. The compact set on
which it is minimized is allowed to have two components. -/
theorem exterior_minimum (hw : Continuous (deriv w))
    (tail : ∃ R : ℝ, ∀ x, R ≤ |x| → deriv w x = 0)
    (ht : 0 < T) (hz : 1 + T * deriv w x₀ = 0)
    (hmin : ∀ x, x ≠ x₀ → deriv w x₀ < deriv w x)
    (hl : l < x₀) (hr : x₀ < r) :
    ∃ m : ℝ, m ≤ 0 ∧ 0 < 1 + T*m ∧ ∀ x ∈ Iic l ∪ Ici r, m ≤ deriv w x := by
  obtain ⟨R,far⟩ := tail
  let D := max R |l|
  let S := Icc (-D) D ∩ (Iic l ∪ Ici r)
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_Iic.union isClosed_Ici)
  have he : l ∈ S := ⟨abs_le.mp (le_max_right _ _), Or.inl (show l ≤ l from le_rfl)⟩
  obtain ⟨y,hy,hymin⟩ := hs.exists_isMinOn ⟨l,he⟩ hw.continuousOn
  have hy₀ : y ≠ x₀ := by
    rcases hy.2 with h | h
    · exact (lt_of_le_of_lt h hl).ne
    · exact (lt_of_lt_of_le hr h).ne'
  have pos : 0 < 1 + T * deriv w y := by
    linarith only [hz,mul_lt_mul_of_pos_left (hmin y hy₀) ht]
  refine ⟨min 0 (deriv w y),min_le_left _ _,?_,?_⟩
  · rcases min_choice 0 (deriv w y) with h | h
    · rw [h,mul_zero,add_zero]
      exact zero_lt_one
    · rw [h]
      exact pos
  · intro x hx
    rcases le_or_gt |x| D with h | h
    · exact (min_le_right _ _).trans (hymin (show x ∈ S from ⟨abs_le.mp h,hx⟩))
    · rw [far x ((le_max_left _ _).trans h.le)]
      exact min_le_left _ _

/-- For m ≤ 0 the right endpoint gives the worst slope. -/
theorem slope_interval {m : ℝ} (hm : m ≤ 0) (ht : 0 < T) (h : 0 < 1 + T*m) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ T ∧
      ∀ t ∈ Icc 0 (T+δ), ∀ s : ℝ, m ≤ s → c ≤ 1 + t*s := by
  let c := (1+T*m)/2
  have hc : c < 1+T*m := half_lt_self h
  have hf : Continuous (fun t : ℝ => 1 + t*m) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have he : ∀ᶠ t in 𝓝 T, c < 1 + t*m := hf.continuousAt (Ioi_mem_nhds hc)
  obtain ⟨d,hd,near⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  let δ := min T d
  have hδ : 0 < δ := lt_min ht hd
  have hlast : c < 1 + (T+δ)*m := by
    apply near
    rw [Metric.mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_of_pos hδ]
    exact min_le_right _ _
  refine ⟨c,δ,half_pos h,hδ,min_le_left _ _,?_⟩
  intro t htime s hs
  have hm' := (mul_le_mul_of_nonpos_right htime.2 hm).trans
    (mul_le_mul_of_nonneg_left hs htime.1)
  linarith only [hlast,hm']

structure OuterSlice (w : ℝ → ℝ) (l r t c : ℝ) : Prop where
  speed : Differentiable ℝ w
  ordered : l < r
  positive : 0 < c
  spacing : ∀ x ∈ Iic l ∪ Ici r, c ≤ 1 + t * deriv w x
  gap : c*(r-l) ≤ X w t r - X w t l

/-- One choice of constants works on the whole interval from zero
through a positive time beyond the first compression. -/
theorem outer_interval (hw : ContDiff ℝ 1 w)
    (tail : ∃ R : ℝ, ∀ x, R ≤ |x| → deriv w x = 0)
    (ht : 0 < T) (hz : 1 + T * deriv w x₀ = 0)
    (hmin : ∀ x, x ≠ x₀ → deriv w x₀ < deriv w x)
    (hl : l < x₀) (hr : x₀ < r) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ δ ≤ T ∧
      ∀ t ∈ Icc 0 (T+δ), OuterSlice w l r t c := by
  obtain ⟨hd,hc⟩ := contDiff_one_iff_deriv.mp hw
  obtain ⟨m,hm,hpos,lower⟩ := exterior_minimum hc tail ht hz hmin hl hr
  have gap := terminal_gap hd ht hz hmin hl hr
  have hrl := sub_pos.mpr (hl.trans hr)
  let b := (w r-w l)/(r-l)
  have secant (s : ℝ) : (1 + s*b)*(r-l) = X w s r - X w s l := by
    unfold X b
    rw [add_mul, mul_assoc, div_mul_cancel₀ _ hrl.ne']
    ring
  have hb : 0 < 1 + T*b := by
    have p : 0 < (1 + T*b)*(r-l) := (secant T).symm ▸ sub_pos.mpr gap
    exact pos_of_mul_pos_left p hrl.le
  have hmb : 0 < 1 + T * min m b := by
    rcases min_choice m b with h | h
    · rw [h]
      exact hpos
    · rw [h]
      exact hb
  obtain ⟨c,δ,hc₀,hδ,hδT,hs⟩ :=
    slope_interval ((min_le_left m b).trans hm) ht hmb
  refine ⟨c,δ,hc₀,hδ,hδT,fun s htime => ⟨hd,hl.trans hr,hc₀,?_,?_⟩⟩
  · exact fun x hx => hs s htime _ ((min_le_left _ _).trans (lower x hx))
  · rw [← secant s]
    exact mul_le_mul_of_nonneg_right (hs s htime b (min_le_right _ _)) hrl.le

theorem outer_near (hw : ContDiff ℝ 1 w)
    (tail : ∃ R : ℝ, ∀ x, R ≤ |x| → deriv w x = 0)
    (ht : 0 < T) (hz : 1 + T * deriv w x₀ = 0)
    (hmin : ∀ x, x ≠ x₀ → deriv w x₀ < deriv w x)
    (hl : l < x₀) (hr : x₀ < r) :
    ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ t : ℝ, |t-T| ≤ δ → OuterSlice w l r t c := by
  obtain ⟨c,δ,hc,hδ,hδT,est⟩ := outer_interval hw tail ht hz hmin hl hr
  refine ⟨c,δ,hc,hδ,?_⟩
  intro s hs
  obtain ⟨a,b⟩ := abs_le.mp hs
  exact est s ⟨by linarith only [hδT,a],by linarith only [b]⟩

/-- The target is the complement of the open interval between the two images. -/
def outerImage (w : ℝ → ℝ) (l r t : ℝ) :=
  Iic (X w t l) ∪ Ici (X w t r)

/-- Only values on outerImage are used. -/
def outerInverse (w : ℝ → ℝ) (l r t : ℝ) : ℝ → ℝ :=
  Function.invFunOn (X w t) (Iic l ∪ Ici r)

namespace OuterSlice
variable (p : OuterSlice w l r t c)
include p

theorem separated : X w t l < X w t r :=
  sub_pos.mp ((mul_pos p.positive (sub_pos.mpr p.ordered)).trans_le p.gap)

/-- When x and y lie on different rays, the middle increment is
estimated by the secant, without a sign condition on the slope there. -/
theorem expand {x y : ℝ} (hx : x ∈ Iic l ∪ Ici r) (hy : y ∈ Iic l ∪ Ici r)
    (hxy : x ≤ y) : c * (y-x) ≤ X w t y - X w t x := by
  have hd : Differentiable ℝ (X w t) :=
    fun z => (plane_slope p.speed t z).differentiableAt
  have ray (S : Set ℝ) (cv : Convex ℝ S) (hs : S ⊆ Iic l ∪ Ici r) :
      ∀ u ∈ S, ∀ v ∈ S, u ≤ v → c * (v-u) ≤ X w t v - X w t u := by
    apply cv.mul_sub_le_image_sub_of_le_deriv hd.continuous.continuousOn hd.differentiableOn
    intro z hz
    rw [(plane_slope p.speed t z).deriv]
    exact p.spacing z (hs (interior_subset hz))
  have left := ray (Iic l) (convex_Iic l) subset_union_left
  have right := ray (Ici r) (convex_Ici r) subset_union_right
  rcases hx with hx | hx
  · rcases hy with hy | hy
    · exact left x hx y hy hxy
    · have h₁ := left x hx l (show l ≤ l from le_rfl) hx
      have h₂ := right r (show r ≤ r from le_rfl) y hy hy
      linarith only [h₁,p.gap,h₂]
  · have hy' : r ≤ y := (show r ≤ x from hx).trans hxy
    exact right x hx y hy' hxy

theorem monotone : StrictMonoOn (X w t) (Iic l ∪ Ici r) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((mul_pos p.positive (sub_pos.mpr hxy)).trans_le (p.expand hx hy hxy.le))

theorem expand_abs {x y : ℝ} (hx : x ∈ Iic l ∪ Ici r) (hy : y ∈ Iic l ∪ Ici r) :
    c * |x-y| ≤ |X w t x-X w t y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact (p.expand hy hx h).trans (le_abs_self _)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h),abs_sub_comm (X w t x)]
    exact (p.expand hx hy h).trans (le_abs_self _)

theorem image_left : X w t '' Iic l = Iic (X w t l) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact p.monotone.monotoneOn (Or.inl hx) (Or.inl (show l ≤ l from le_rfl)) hx
  · intro hy
    let d := (X w t l-y)/c
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hy) p.positive.le
    have h₁ : l-d ≤ l := sub_le_self _ hd
    have h₂ := p.expand (x := l-d) (y := l) (Or.inl h₁) (Or.inl (show l ≤ l from le_rfl)) h₁
    have he : d*c = X w t l-y := div_mul_cancel₀ _ p.positive.ne'
    have h₃ : X w t (l-d) ≤ y := by linarith only [h₂,he]
    have hc : Continuous (X w t) :=
      continuous_iff_continuousAt.mpr fun z => (plane_slope p.speed t z).continuousAt
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc h₁ hc.continuousOn (show
      y ∈ Icc (X w t (l-d)) (X w t l) from ⟨h₃,hy⟩)
    exact ⟨x,hx.2,eq⟩

theorem image_right : X w t '' Ici r = Ici (X w t r) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact p.monotone.monotoneOn (Or.inr (show r ≤ r from le_rfl)) (Or.inr hx) hx
  · intro hy
    let d := (y-X w t r)/c
    have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hy) p.positive.le
    have h₁ : r ≤ r+d := le_add_of_nonneg_right hd
    have h₂ := p.expand (x := r) (y := r+d) (Or.inr (show r ≤ r from le_rfl)) (Or.inr h₁) h₁
    have he : d*c = y-X w t r := div_mul_cancel₀ _ p.positive.ne'
    have h₃ : y ≤ X w t (r+d) := by linarith only [h₂,he]
    have hc : Continuous (X w t) :=
      continuous_iff_continuousAt.mpr fun z => (plane_slope p.speed t z).continuousAt
    obtain ⟨x,hx,eq⟩ := intermediate_value_Icc h₁ hc.continuousOn (show
      y ∈ Icc (X w t r) (X w t (r+d)) from ⟨hy,h₃⟩)
    exact ⟨x,hx.1,eq⟩

theorem image_outer : X w t '' (Iic l ∪ Ici r) = outerImage w l r t := by
  rw [image_union,p.image_left,p.image_right,outerImage]

theorem unique {y : ℝ} (hy : y ∈ outerImage w l r t) :
    ∃! x, x ∈ Iic l ∪ Ici r ∧ X w t x = y := by
  rw [← p.image_outer] at hy
  obtain ⟨x,hx,he⟩ := hy
  exact ⟨x,⟨hx,he⟩,fun z hz => p.monotone.injOn hz.1 hx (hz.2.trans he.symm)⟩

theorem inverse_spec {y : ℝ} (hy : y ∈ outerImage w l r t) :
    outerInverse w l r t y ∈ Iic l ∪ Ici r ∧ X w t (outerInverse w l r t y) = y := by
  rw [← p.image_outer] at hy
  exact Function.invFunOn_pos hy

theorem inverse_left {x : ℝ} (hx : x ∈ Iic l ∪ Ici r) :
    outerInverse w l r t (X w t x) = x :=
  p.monotone.injOn.leftInvOn_invFunOn hx

/-- Two different times may have different image sets. Taking s=t
gives the Lipschitz estimate even across the gap between the rays. -/
theorem inverse_motion {s d x y : ℝ} (q : OuterSlice w l r s d)
    (hx : x ∈ outerImage w l r t) (hy : y ∈ outerImage w l r s) :
    |outerInverse w l r t x - outerInverse w l r s y| ≤
      (|x-y| + |t-s| * |w (outerInverse w l r s y)|)/c := by
  obtain ⟨hl,he⟩ := p.inverse_spec hx
  obtain ⟨hr,hf⟩ := q.inverse_spec hy
  have h := p.expand_abs hl hr
  rw [he] at h
  have shift (z : ℝ) : X w t z = X w s z + (t-s)*w z := by unfold X; ring
  rw [shift,hf,← sub_sub] at h
  apply (le_div_iff₀' p.positive).mpr
  rw [← abs_mul]
  refine h.trans ?_
  rw [sub_eq_add_neg (x-y)]
  exact (abs_add_le _ _).trans_eq (by rw [abs_neg])

theorem inverse_lipschitz {x y : ℝ} (hx : x ∈ outerImage w l r t)
    (hy : y ∈ outerImage w l r t) :
    |outerInverse w l r t x - outerInverse w l r t y| ≤ |x-y|/c := by
  simpa only [sub_self, abs_zero, zero_mul, add_zero] using p.inverse_motion p hx hy

theorem inverse_continuous :
    ContinuousOn (outerInverse w l r t) (outerImage w l r t) := by
  have h : LipschitzOnWith ⟨c⁻¹,inv_nonneg.mpr p.positive.le⟩
      (outerInverse w l r t) (outerImage w l r t) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    simpa only [div_eq_inv_mul] using p.inverse_lipschitz hx hy
  exact h.continuousOn

theorem inverse_differentiable {y : ℝ} (hy : y ∈ interior (outerImage w l r t)) :
    HasDerivAt (outerInverse w l r t)
      (1+t*deriv w (outerInverse w l r t y))⁻¹ y := by
  have hn := mem_interior_iff_mem_nhds.mp hy
  have hp := p.positive.trans_le (p.spacing _ (p.inverse_spec (interior_subset hy)).1)
  exact HasDerivAt.of_local_left_inverse (p.inverse_continuous.continuousAt hn)
    (plane_slope p.speed t _) hp.ne' (eventually_of_mem hn fun _ h => (p.inverse_spec h).2)

end OuterSlice
end
end Cusp.SimpleWave
