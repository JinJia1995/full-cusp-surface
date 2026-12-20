import PlaneWindow

/-!
# Longitudinal derivatives near the first compression

The terminal spacing has a positive second derivative at the central
label. The spacing is affine in time, so its second label derivative
is jointly continuous. We choose one rectangle on which this derivative
stays positive and the compression rate is Lipschitz in the label.
-/
namespace Cusp.SimpleWave
open Filter Set Frame Normal
open scoped Topology ContDiff
noncomputable section

variable {ι : Type} {E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

set_option maxHeartbeats 1200000 in
theorem Reference.fiber_window (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) :
    ∃ r m M L : ℝ, 0 < r ∧ r < ref.r ∧ 0 < m ∧ 0 < M ∧ 0 < L ∧
      (∀ s : ℝ, |s-Plane.T w x₀| < r → ∀ p : ℝ, |p| ≤ r →
        m ≤ deriv (deriv (fun a => deriv ref.ξ a + s * deriv (w ∘ ref.ξ) a)) p ∧
        deriv (deriv (fun a => deriv ref.ξ a + s * deriv (w ∘ ref.ξ) a)) p ≤ M) ∧
      (∀ p : ℝ, |p| ≤ r →
        |deriv (w ∘ ref.ξ) p - deriv (w ∘ ref.ξ) 0| ≤ L * |p|) := by
  let T := Plane.T w x₀
  let J := fun s a : ℝ => deriv ref.ξ a + s * deriv (w ∘ ref.ξ) a
  let F := fun z : ℝ × ℝ => deriv (deriv (J z.1)) z.2
  let D := F (T,0)
  have hξ : 0 < deriv ref.ξ 0 :=
    ref.slope 0 (by rw [abs_zero]; exact mul_pos zero_lt_two ref.width)
  obtain ⟨_,_,_,pos,_⟩ :=
    terminal_of_compression wave.speed ref.smooth ref.center hξ wave.compression
  have hD : 0 < D := pos
  have sx := (contDiff_infty_iff_deriv.mp ref.smooth).2
  have sw := (contDiff_infty_iff_deriv.mp (wave.speed.comp ref.smooth)).2
  obtain ⟨dx₂,sx₂⟩ := contDiff_infty_iff_deriv.mp sx
  obtain ⟨dw₂,sw₂⟩ := contDiff_infty_iff_deriv.mp sw
  obtain ⟨dx₃,sx₃⟩ := contDiff_infty_iff_deriv.mp sx₂
  obtain ⟨dw₃,sw₃⟩ := contDiff_infty_iff_deriv.mp sw₂
  have first (s : ℝ) : deriv (J s) = fun a =>
      deriv (deriv ref.ξ) a + s * deriv (deriv (w ∘ ref.ξ)) a :=
    funext fun a => ((dx₂ a).hasDerivAt.add ((dw₂ a).hasDerivAt.const_mul s)).deriv
  have formula : F = fun z : ℝ × ℝ =>
      deriv (deriv (deriv ref.ξ)) z.2 + z.1 * deriv (deriv (deriv (w ∘ ref.ξ))) z.2 := by
    funext z
    unfold F
    rw [first]
    exact ((dx₃ z.2).hasDerivAt.add ((dw₃ z.2).hasDerivAt.const_mul z.1)).deriv
  have cont : Continuous F := by
    rw [formula]
    exact (sx₃.continuous.comp continuous_snd).add
      (continuous_fst.mul (sw₃.continuous.comp continuous_snd))
  have near : ∀ᶠ z in 𝓝 (T,(0:ℝ)), F z ∈ Ioo (D/2) (2*D) := by
    refine (cont.tendsto (T,0)).eventually (Ioo_mem_nhds ?_ ?_)
    · change D/2 < D
      linarith only [hD]
    · change D < 2*D
      linarith only [hD]
  obtain ⟨ε,hε,bounds⟩ := Metric.eventually_nhds_iff.mp near
  let r := min ref.r ε / 2
  have hr : 0 < r := half_pos (lt_min ref.width hε)
  have hrr : r < ref.r :=
    (half_lt_self (lt_min ref.width hε)).trans_le (min_le_left _ _)
  have hre : r < ε :=
    (half_lt_self (lt_min ref.width hε)).trans_le (min_le_right _ _)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -r) (b := r)).exists_bound_of_continuousOn
    sw₂.continuous.continuousOn
  refine ⟨r,D/2,2*D,max 1 B,hr,hrr,half_pos hD,mul_pos zero_lt_two hD,
    zero_lt_one.trans_le (le_max_left _ _),?_,?_⟩
  · intro s hs p hp
    have hd : dist (s,p) (T,(0:ℝ)) < ε := by
      rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,sub_zero]
      exact ⟨hs.trans hre,hp.trans_lt hre⟩
    exact ⟨(bounds hd).1.le,(bounds hd).2.le⟩
  · intro p hp
    have h₀ : (0:ℝ) ∈ Icc (-r) r := ⟨neg_nonpos.mpr hr.le,hr.le⟩
    have hp' : p ∈ Icc (-r) r := abs_le.mp hp
    have h := Convex.norm_image_sub_le_of_norm_deriv_le
      (f := deriv (w ∘ ref.ξ)) (fun x _ => dw₂ x) hB (convex_Icc _ _) h₀ hp'
    rw [Real.norm_eq_abs,Real.norm_eq_abs,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end
end Cusp.SimpleWave
