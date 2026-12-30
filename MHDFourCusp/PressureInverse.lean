import MHDFourCusp.Pressure
import LevelInverse
import BranchInverse

/-!
# A common interval of pressure labels

We use the scalar root and level section lemmas of the upstream project.
First obtain the inverse on the whole closed time strip by monotonicity.
Only in the interior do we invoke a smooth inverse in both variables.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.Pressure
open Cusp.FromGraph PlaneEquations
open Set Filter
open scoped Topology ContDiff
noncomputable section

def fiber (f : Scalar) (t a : ℝ) := f (t,a)
def vertical (f : Scalar) (q : Point) := (q.1, f q)

structure Strip (f : Scalar) (I : Set ℝ) (b r : ℝ) : Prop where
  radius : 0 < r
  center : ∀ t ∈ I, |f (t,b)| ≤ r/8
  derivative : ∀ t ∈ I, ∀ a ∈ Icc (b-r) (b+r), 1/2 ≤ deriv (fiber f t) a

namespace Strip
variable {f : Scalar} {I : Set ℝ} {b r t a α : ℝ} (h : Strip f I b r)
include h

theorem deriv_at (ht : t ∈ I) (ha : a ∈ Icc (b-r) (b+r)) :
    HasDerivAt (fiber f t) (deriv (fiber f t) a) a :=
  (differentiableAt_of_deriv_ne_zero
    ((show (0:ℝ) < 1/2 by norm_num).trans_le (h.derivative t ht a ha)).ne').hasDerivAt

theorem root (ht : t ∈ I) (ha : |α| ≤ r/4) :
    ∃ x, InnerRoot (fiber f t) (b-r) (b+r) α x := by
  have h₁ : b-r < b := sub_lt_self _ h.radius
  have h₂ : b < b+r := lt_add_of_pos_right _ h.radius
  have span := (h₁.trans h₂).le
  have hd := fun a ha => h.deriv_at ht (a := a) ha
  have hb : b ∈ Icc (b-r) (b+r) := ⟨h₁.le,h₂.le⟩
  have hp : ∀ a ∈ Icc (b-r) (b+r), 0 < deriv (fiber f t) a :=
    fun a h' => lt_of_lt_of_le (by norm_num) (h.derivative t ht a h')
  have hy : |fiber f t b| ≤ r/8 := h.center t ht
  refine branch_root span hd hp ?_ ?_
  · obtain ⟨z,hz,he⟩ := branch_secant hd (left_mem_Icc.mpr span) hb h₁
    rw [sub_sub_cancel] at he
    linarith only [he, mul_le_mul_of_nonneg_right (h.derivative t ht z hz) h.radius.le,
      (abs_le.mp hy).2, (abs_le.mp ha).1, h.radius]
  · obtain ⟨z,hz,he⟩ := branch_secant hd hb (right_mem_Icc.mpr span) h₂
    rw [add_sub_cancel_left] at he
    linarith only [he, mul_le_mul_of_nonneg_right (h.derivative t ht z hz) h.radius.le,
      (abs_le.mp hy).1, (abs_le.mp ha).2, h.radius]

omit h in
theorem root_unique {x y : ℝ} (hx : InnerRoot (fiber f t) (b-r) (b+r) α x)
    (hy : InnerRoot (fiber f t) (b-r) (b+r) α y) : x = y :=
  hy.2.2 x (Ioo_subset_Icc_self hx.1) hx.2.1

end Strip

open Classical in
def inverse (f : Scalar) (b r : ℝ) (q : Point) : ℝ :=
  if h : ∃ x, InnerRoot (fiber f q.1) (b-r) (b+r) q.2 x then h.choose else b

namespace Strip
variable {f : Scalar} {I : Set ℝ} {b r : ℝ} {q : Point} (h : Strip f I b r)
include h

theorem spec (ht : q.1 ∈ I) (ha : |q.2| ≤ r/4) :
    InnerRoot (fiber f q.1) (b-r) (b+r) q.2 (inverse f b r q) := by
  have hr := h.root ht ha
  rw [inverse,dif_pos hr]
  exact hr.choose_spec

theorem displacement (ht : q.1 ∈ I) (ha : |q.2| ≤ r/4) {x : ℝ}
    (hx : x ∈ Icc (b-r) (b+r)) :
    |inverse f b r q - x| ≤ 2 * |q.2 - f (q.1,x)| := by
  have hs := h.spec ht ha
  have H := branch_lower (fun a ha => h.deriv_at ht (a := a) ha)
    (h.derivative q.1 ht) (Ioo_subset_Icc_self hs.1) hx
  rw [hs.2.1] at H
  change _ ≤ 2 * |q.2 - fiber f q.1 x|
  linarith only [H]

theorem continuous (hc : ∀ a ∈ Icc (b-r) (b+r), ContinuousOn (fun t => f (t,a)) I) :
    ContinuousOn (inverse f b r) (I ×ˢ {x | |x| ≤ r/4}) := by
  intro q hq
  have hx := h.spec hq.1 hq.2
  have hm := Ioo_subset_Icc_self hx.1
  have he : f (q.1,inverse f b r q) = q.2 := hx.2.1
  let D := I ×ˢ {x : ℝ | |x| ≤ r/4}
  have ht : Tendsto Prod.fst (𝓝[D] q) (𝓝[I] q.1) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hz => hz.1)
  have hs : Tendsto Prod.snd (𝓝[D] q) (𝓝 q.2) :=
    continuous_snd.continuousWithinAt
  have hu := (hc _ hm _ hq.1).tendsto.comp ht
  have hv := ((hs.sub hu).abs.const_mul 2)
  simp only [he,sub_self,abs_zero,mul_zero] at hv
  rw [ContinuousWithinAt,tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [Real.dist_eq]
  exact h.displacement hp.1 hp.2 hm

/-- The chosen roots are smooth on the open part by the upstream
joint level section theorem. -/
theorem smooth (ht : I ∈ 𝓝 q.1) (ha : |q.2| < r/4)
    (hf : ContDiffAt ℝ ∞ f (vertical (inverse f b r) q)) :
    ContDiffAt ℝ ∞ (inverse f b r) q := by
  let p : Point → ℝ → ℝ := fun w a => f (w.1,a)
  let a := inverse f b r q
  have hI := mem_of_mem_nhds ht
  have hr := h.spec hI ha.le
  have hmem : a ∈ Icc (b-r) (b+r) := Ioo_subset_Icc_self hr.1
  have hs : ContDiffAt ℝ ∞ (Function.uncurry p) (q,a) :=
    hf.comp (q,a) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
  have hn := ((show (0:ℝ) < 1/2 by norm_num).trans_le (h.derivative _ hI _ hmem)).ne'
  obtain ⟨g,hg,hga,he⟩ := level_section (l := ContinuousLinearMap.snd ℝ ℝ ℝ) hs
    (h.deriv_at hI hmem) hn hr.2.1
  have hg' : g q ∈ Ioo (b-r) (b+r) := hga.symm ▸ hr.1
  have heq : inverse f b r =ᶠ[𝓝 q] g := by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds ht,
      (continuous_snd.abs.continuousAt (x := q)).preimage_mem_nhds (gt_mem_nhds ha),
      hg.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hg'),he] with z hz hz' hz'' he'
    have hα : |z.2| < r/4 := hz'
    exact ((h.spec hz hα.le).2.2 (g z) (Ioo_subset_Icc_self hz'') he').symm
  exact hg.congr_of_eventuallyEq heq

theorem at_center (t : ℝ) (ht : t ∈ I) (hf : f (t,b) = 0) :
    inverse f b r (t,0) = b := by
  have hs := h.spec (q := (t,0)) ht (by simp; linarith [h.radius])
  exact (hs.2.2 b ⟨sub_le_self _ h.radius.le,le_add_of_nonneg_right h.radius.le⟩ hf).symm

end Strip
end
end MHDFourCusp.MHD.Pressure
