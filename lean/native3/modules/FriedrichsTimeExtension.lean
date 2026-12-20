import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace Cusp.LocalConstruction
open Set
open scoped ContDiff
noncomputable section

/-- A global smooth time change that is the identity on the working
closed interval, and always lands in the constructed open interval. -/
theorem smooth_time_retraction {τ : ℝ} (hτ : 0 < τ) :
    ∃ a : ℝ, 0 < a ∧ a < τ ∧ ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ t, h t ∈ Ioo (-τ) τ) ∧ (∀ t ∈ Icc (-a) a, h t = t) := by
  let b : ContDiffBump (0:ℝ) :=
    { rIn := τ/4, rOut := τ/2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let h := fun t : ℝ => t*b t
  refine ⟨τ/4,by positivity,by linarith,h,contDiff_id.mul b.contDiff,?_,?_⟩
  · intro t
    have H : |h t| < τ := by
      rw [show |h t| = |t| * b t by rw [abs_mul,abs_of_nonneg (b.nonneg' t)]]
      by_cases ht : τ/2 ≤ |t|
      · have hz : b t = 0 := b.zero_of_le_dist (by simpa only [dist_zero_right,Real.norm_eq_abs,b] using ht)
        simp [hz,hτ]
      · have h₁ : |t| * b t ≤ |t| * 1 := mul_le_mul_of_nonneg_left (b.le_one (x := t)) (abs_nonneg _)
        linarith
    exact abs_lt.mp H
  · intro t ht
    have hball : t ∈ Metric.closedBall (0:ℝ) b.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      exact abs_le.mpr ht
    rw [show h t = t*b t from rfl,b.one_of_mem_closedBall hball,mul_one]

theorem smooth_time_retraction_quarter {τ : ℝ} (hτ : 0 < τ) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧
      (∀ t, h t ∈ Ioo (-τ) τ) ∧ (∀ t ∈ Icc (-(τ/4)) (τ/4), h t = t) := by
  let b : ContDiffBump (0:ℝ) :=
    { rIn := τ/4, rOut := τ/2, rIn_pos := by positivity, rIn_lt_rOut := by linarith }
  let h := fun t : ℝ => t*b t
  refine ⟨h,contDiff_id.mul b.contDiff,?_,?_⟩
  · intro t
    have H : |h t| < τ := by
      rw [show |h t| = |t| * b t by rw [abs_mul,abs_of_nonneg (b.nonneg' t)]]
      by_cases ht : τ/2 ≤ |t|
      · have hz : b t = 0 := b.zero_of_le_dist (by simpa only [dist_zero_right,Real.norm_eq_abs,b] using ht)
        simp [hz,hτ]
      · have h₁ : |t| * b t ≤ |t| * 1 := mul_le_mul_of_nonneg_left (b.le_one (x := t)) (abs_nonneg _)
        linarith
    exact abs_lt.mp H
  · intro t ht
    have hball : t ∈ Metric.closedBall (0:ℝ) b.rIn := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      exact abs_le.mpr ht
    rw [show h t = t*b t from rfl,b.one_of_mem_closedBall hball,mul_one]

theorem smooth_on_cylinder_extend_time {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ℝ × X → E) {τ : ℝ} (hτ : 0 < τ)
    (hF : ContDiffOn ℝ ∞ F (Ioo (-τ) τ ×ˢ univ)) :
    ∃ a : ℝ, 0 < a ∧ a < τ ∧ ∃ G : ℝ × X → E, ContDiff ℝ ∞ G ∧
      ∀ t ∈ Icc (-a) a, ∀ x, G (t,x) = F (t,x) := by
  obtain ⟨a,ha,hlt,h,hh,hm,he⟩ := smooth_time_retraction hτ
  let g : ℝ × X → ℝ × X := fun z => (h z.1,z.2)
  have hg : ContDiff ℝ ∞ g := (hh.comp contDiff_fst).prodMk contDiff_snd
  have hm' : MapsTo g univ (Ioo (-τ) τ ×ˢ univ) := fun z _ => ⟨hm z.1,mem_univ _⟩
  refine ⟨a,ha,hlt,F ∘ g,contDiffOn_univ.mp (hF.comp hg.contDiffOn hm'),
    fun t ht x => ?_⟩
  simp only [Function.comp_apply,g,he t ht]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.smooth_on_cylinder_extend_time
