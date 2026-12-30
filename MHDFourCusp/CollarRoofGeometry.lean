import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A roof for attaching a single centered local solution. Old roofs
need only be Lipschitz in the longitudinal coordinate. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof

def tent (s c r H x : ℝ) := s + min H ((r-|x-c|)/2)

def joined (R : ℝ → ℝ) (s c r H x : ℝ) := max (R x) (tent s c r H x)

theorem tent_slope (s c r H x y : ℝ) : tent s c r H x - tent s c r H y ≤ |x-y|/2 := by
  have ha := abs_sub_abs_le_abs_sub (y-c) (x-c)
  rw [show y-c-(x-c) = y-x by ring,abs_sub_comm y x] at ha
  unfold tent
  rcases le_total H ((r-|y-c|)/2) with h|h
  · rw [min_eq_left h]
    linarith only [min_le_left H ((r-|x-c|)/2),abs_nonneg (x-y)]
  · rw [min_eq_right h]
    linarith only [min_le_right H ((r-|x-c|)/2),ha]

theorem joined_slope {R : ℝ → ℝ}
    (hR : ∀ x y, R x-R y ≤ |x-y|/2) (s c r H x y : ℝ) :
    joined R s c r H x - joined R s c r H y ≤ |x-y|/2 := by
  unfold joined
  rw [sub_le_iff_le_add]
  apply max_le
  · linarith only [hR x y,le_max_left (R y) (tent s c r H y)]
  · linarith only [tent_slope s c r H x y,le_max_right (R y) (tent s c r H y)]

theorem tent_unchanged_outside {R : ℝ → ℝ}
    (hR : ∀ x y, R x-R y ≤ |x-y|/2)
    {s c r H x : ℝ} (hr : 0 ≤ r) (hl : s ≤ R (c-r)) (hu : s ≤ R (c+r))
    (hx : r ≤ |x-c|) :
    joined R s c r H x = R x := by
  apply max_eq_left
  have hb : tent s c r H x ≤ s+(r-|x-c|)/2 := by
    unfold tent
    exact add_le_add_left (min_le_right _ _) _
  rw [le_abs] at hx
  rcases hx with hx|hx
  · have hxc : 0 ≤ x-c := hr.trans hx
    have h := hR (c+r) x
    rw [abs_of_nonneg hxc] at hb
    rw [abs_of_nonpos (by linarith : c+r-x ≤ 0)] at h
    linarith only [hb,h,hu]
  · have hxc : x-c ≤ 0 := by linarith
    have h := hR (c-r) x
    rw [abs_of_nonpos hxc] at hb
    rw [abs_of_nonneg (by linarith : 0 ≤ c-r-x)] at h
    linarith only [hb,h,hl]

theorem centered_target {s c r H t x : ℝ} (hx : |x-c| ≤ r/2)
    (ht : t-s < H) (hr : t-s < r/4) : t < tent s c r H x := by
  unfold tent
  have hh : t-s < min H ((r-|x-c|)/2) := lt_min ht (by linarith only [hx,hr])
  linarith only [hh]

theorem backwards_below {R : ℝ → ℝ} (hR : ∀ x y, R x-R y ≤ |x-y|/2)
    {ν t x u y : ℝ} (hν : ν ≤ 2) (ht : u ≤ t) (hx : |x-y| ≤ ν*(t-u))
    (h : t < R x) : u < R y := by
  have hb := hx.trans (mul_le_mul_of_nonneg_right hν (sub_nonneg.mpr ht))
  linarith only [hR x y,hb,h]

theorem backwards_in_slab {s c r H ν t x u y : ℝ} (hν : ν ≤ 2)
    (hs : s ≤ u) (ht : u ≤ t) (hx : |x-y| ≤ ν*(t-u))
    (h : t < tent s c r H x) :
    u < tent s c r H y ∧ |y-c| < r := by
  have h' := backwards_below (tent_slope s c r H) hν ht hx h
  refine ⟨h',?_⟩
  have hb := (add_le_add_left (min_le_right H ((r-|y-c|)/2)) s)
  change u < s+min H ((r-|y-c|)/2) at h'
  linarith only [hs,hb,h']

/-- A strictly interior comparison point permits a slightly wider
closed backward box. The extra width can be charged only once against
the old roof margin. -/
theorem backwards_below_margin {R : ℝ → ℝ}
    (hR : ∀ x y, R x-R y ≤ |x-y|/2)
    {ν t x u y η : ℝ} (hν : ν ≤ 2) (ht : u ≤ t)
    (hx : |x-y| ≤ ν*(t-u)+η) (hη : η ≤ R x-t) (h : t < R x) :
    u < R y := by
  have hh := mul_le_mul_of_nonneg_right hν (sub_nonneg.mpr ht)
  linarith only [hR x y,hx,hη,h,hh]

theorem compare_margin {R : ℝ → ℝ} {s c r H t x : ℝ}
    (ht : s < t) (ho : t < R x) (hn : t < tent s c r H x) :
    ∃ η > (0:ℝ), η ≤ R x-t ∧ (7/4)*(t-s)+η < r-|x-c| ∧ t < s+H := by
  have h1 := add_le_add_left (min_le_right H ((r-|x-c|)/2)) s
  have h2 := add_le_add_left (min_le_left H ((r-|x-c|)/2)) s
  change t < s+min H ((r-|x-c|)/2) at hn
  have hside : 0 < r-|x-c|-(7/4)*(t-s) := by linarith only [ht,hn,h1]
  let η := min (R x-t) ((r-|x-c|-(7/4)*(t-s))/2)
  exact ⟨η,lt_min (sub_pos.mpr ho) (half_pos hside),min_le_left _ _,
    by have he := min_le_right (R x-t) ((r-|x-c|-(7/4)*(t-s))/2)
       change _ + min (R x-t) ((r-|x-c|-(7/4)*(t-s))/2) < _
       linarith only [he,hside],
    hn.trans_le h2⟩

end MHDFourCusp.CollarRoof
#print axioms MHDFourCusp.CollarRoof.tent_unchanged_outside
#print axioms MHDFourCusp.CollarRoof.backwards_in_slab

#print axioms MHDFourCusp.CollarRoof.compare_margin
