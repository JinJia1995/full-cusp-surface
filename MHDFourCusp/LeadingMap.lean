import MHDFourCusp.InitialTest

/-!
# The leading label map and the available interval of labels

The map appears in the expansion of the actual characteristic position.
Its strict increase at the critical time determines which initial labels
are present in a fixed physical neighborhood. It is never substituted for
a nonlinear MHD solution.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD
open Set
open scoped ContDiff Topology
noncomputable section

def leading (i : Family) (s a : ℝ) : ℝ := a + s * genuine i rest * projected i a

def displacement (i : Family) := leading i i.τ (firstLabel i)

theorem leading_smooth (i : Family) (s : ℝ) : ContDiff ℝ ∞ (leading i s) :=
  contDiff_id.add (contDiff_const.mul ((magnetosonicRow i rest).contDiff.comp profile_smooth))

theorem leading_tail (i : Family) (s : ℝ) {a : ℝ} (ha : 1 ≤ |a|) :
    leading i s a = a := by
  simp [leading, projected, profile_outside ha]

theorem leading_deriv (i : Family) (s : ℝ) :
    deriv (leading i s) = fun a => 1 + s * compression rest profile i a := by
  ext a
  have hd := (((magnetosonicRow i rest).contDiff (n := ∞)).comp
    profile_smooth).differentiable (by simp) a
  have d : DifferentiableAt ℝ (projected i) a := hd
  have h := ((hasDerivAt_id' a).add (d.hasDerivAt.const_mul (s * genuine i rest))).deriv
  change deriv (leading i s) a = 1 + s * (genuine i rest * deriv (projected i) a)
  rw [← mul_assoc]
  exact h

theorem leading_min (i : Family) (s : ℝ) :
    deriv (leading i s) (firstLabel i) = 1 - s * i.k := by
  simp only [leading_deriv, (compression_minimum i).1, mul_neg, sub_eq_add_neg]

theorem leading_deriv_gt {i : Family} {a : ℝ} (ha : a ≠ firstLabel i) :
    0 < deriv (leading i i.τ) a := by
  have h := initial_test.strict i a ha
  rw [(compression_minimum i).1] at h
  simp only [leading_deriv, Family.τ, one_div, inv_mul_eq_div]
  have h' : -1 < compression rest profile i a / i.k :=
    (lt_div_iff₀ i.k_pos).mpr (by simpa)
  linarith

theorem leading_strict (i : Family) : StrictMono (leading i i.τ) := by
  have h := (leading_smooth i i.τ).continuous
  apply StrictMonoOn.Iic_union_Ici (a := firstLabel i)
  · apply strictMonoOn_of_deriv_pos (convex_Iic _) h.continuousOn
    rw [interior_Iic]
    exact fun _ ha => leading_deriv_gt (ne_of_lt ha)
  · apply strictMonoOn_of_deriv_pos (convex_Ici _) h.continuousOn
    rw [interior_Ici]
    exact fun _ ha => leading_deriv_gt (ne_of_gt ha)

theorem leading_before (i : Family) {s : ℝ} (hs : 0 ≤ s) (ht : s < i.τ) :
    ∀ a, 0 < deriv (leading i s) a := by
  intro a
  have hl : -i.k ≤ compression rest profile i a := by
    rw [← (compression_minimum i).1]
    rcases eq_or_ne a (firstLabel i) with e|h
    · exact e.symm ▸ le_rfl
    · exact (initial_test.strict i _ h).le
  simp only [leading_deriv]
  have hw := (lt_div_iff₀ i.k_pos).mp ht
  linarith [mul_le_mul_of_nonneg_left hl hs]

theorem leading_after (i : Family) {s : ℝ} (hs : i.τ < s) :
    deriv (leading i s) (firstLabel i) < 0 := by
  rw [leading_min]
  exact sub_neg.mpr ((div_lt_iff₀ i.k_pos).mp hs)

theorem leading_cusp (i : Family) :
    deriv (leading i i.τ) (firstLabel i) = 0 ∧
    deriv (deriv (leading i i.τ)) (firstLabel i) = 0 ∧
    0 < deriv (deriv (deriv (leading i i.τ))) (firstLabel i) := by
  have hf : ContDiff ℝ ∞ (compression rest profile i) := by
    rw [initial_compression]
    exact contDiff_const.mul (contDiff_infty_iff_deriv.mp Bump.smooth).2
  have hd : deriv (deriv (leading i i.τ)) =
      fun a => i.τ * deriv (compression rest profile i) a := by
    rw [leading_deriv]
    ext a
    exact ((((contDiff_infty_iff_deriv.mp hf).1 a).hasDerivAt.const_mul i.τ).const_add 1).deriv
  refine ⟨?_,?_,?_⟩
  · rw [leading_min, Family.τ, one_div, inv_mul_cancel₀ i.k_pos.ne', sub_self]
  · simp only [hd, initial_test.critical i, mul_zero]
  · rw [hd, (((contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf).2).1
      (firstLabel i)).hasDerivAt.const_mul i.τ).deriv]
    exact mul_pos i.τ_pos (initial_test.curvature i)

/-- The radius is independent of the amplitude and of the attained
inverse label map. It depends only on the requested physical width. -/
theorem common_labels (i : Family) {w : ℝ} (hw : 0 < w) :
    ∃ r : ℝ, 0 < r ∧ ∀ (x : ℝ) (α : ℝ → ℝ),
      ContinuousOn α (Icc (x-w) (x+w)) →
      (∀ z ∈ Icc (x-w) (x+w),
        |(z-x) - (leading i i.τ (α z) - displacement i)| ≤ w/2) →
      Icc (firstLabel i - r) (firstLabel i + r) ⊆ α '' Icc (x-w) (x+w) := by
  let a := firstLabel i
  let F := leading i i.τ
  have cont : ContinuousAt F a := (leading_smooth i i.τ).continuous.continuousAt
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp cont (w/2) (by linarith)
  refine ⟨δ/2, by positivity, ?_⟩
  intro x α hc he
  have ht : x-w ≤ x+w := by linarith
  have low := (abs_le.mp (he (x-w) (left_mem_Icc.mpr ht))).1
  have high := (abs_le.mp (he (x+w) (right_mem_Icc.mpr ht))).2
  change -(w/2) ≤ (x-w-x) - (F (α (x-w)) - F a) at low
  change x+w-x - (F (α (x+w)) - F a) ≤ w/2 at high
  apply Subset.trans _ (intermediate_value_Icc ht hc)
  intro b hb
  have hba : dist b a < δ := by
    rw [Real.dist_eq, abs_lt]
    change a-δ/2 ≤ b ∧ b ≤ a+δ/2 at hb
    constructor <;> linarith [hb.1,hb.2]
  have hs := h hba
  rw [Real.dist_eq, abs_lt] at hs
  have sm : StrictMono F := leading_strict i
  exact ⟨sm.le_iff_le.mp (by linarith [hs.1]),sm.le_iff_le.mp (by linarith [hs.2])⟩

end
end MHDFourCusp.MHD
