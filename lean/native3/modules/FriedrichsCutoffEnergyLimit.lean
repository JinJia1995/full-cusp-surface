import FriedrichsTailContinuity
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

namespace Cusp.LocalConstruction
open Set Filter MeasureTheory
open scoped Topology NNReal

/-- A uniform derivative bound passes from the truncated energies to the
full energy. Coercivity then controls the unweighted tails at nearby
times without assuming a uniform tail estimate. -/
theorem continuous_energy_of_cutoff_derivative
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set ℝ} (hs : Convex ℝ s) (u v : ℝ → X → ℝ)
    (χ : ℕ → X → ℝ) (hcM : ∀ n, Measurable (χ n))
    (hc₀ : ∀ n x, 0 ≤ χ n x) (hc₁ : ∀ n x, χ n x ≤ 1)
    (hχ : ∀ x, ∀ᶠ n in atTop, χ n x = 1)
    (hui : ∀ t ∈ s, Integrable (u t) μ)
    (hvi : ∀ t ∈ s, Integrable (v t) μ)
    {c : ℝ} (hc : 0 < c)
    (hco : ∀ t ∈ s, ∀ x, 0 ≤ u t x ∧ c * u t x ≤ v t x)
    (huc : ∀ n, ContinuousOn (fun t => ∫ x, χ n x * u t x ∂μ) s)
    {C : ℝ} (hd : ∀ n t, t ∈ s → ∃ a : ℝ, ‖a‖ ≤ C ∧
      HasDerivAt (fun r => ∫ x, χ n x * v r x ∂μ) a t) :
    ContinuousOn (fun t => ∫ x, u t x ∂μ) s := by
  let U := fun t => ∫ x, u t x ∂μ
  let V := fun t => ∫ x, v t x ∂μ
  let UN := fun n t => ∫ x, χ n x * u t x ∂μ
  let VN := fun n t => ∫ x, χ n x * v t x ∂μ
  have cut_int (a : X → ℝ) (ha : Integrable a μ) (n : ℕ) :
      Integrable (fun x => χ n x * a x) μ := by
    apply Integrable.mono' ha.norm ((hcM n).aestronglyMeasurable.mul ha.aestronglyMeasurable)
    filter_upwards with x
    change ‖χ n x * a x‖ ≤ ‖a x‖
    rw [norm_mul, Real.norm_eq_abs (χ n x), abs_of_nonneg (hc₀ n x)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ n x)
  have hlim (t : ℝ) (ht : t ∈ s) : Tendsto (fun n => VN n t) atTop (𝓝 (V t)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖v t x‖)
        (fun n => (cut_int _ (hvi t ht) n).aestronglyMeasurable) (hvi t ht).norm
    · intro n
      filter_upwards with x
      rw [norm_mul, Real.norm_eq_abs (χ n x), abs_of_nonneg (hc₀ n x)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc₁ n x)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [hχ x] with n hn
      rw [hn,one_mul]
  have hdist (a b : ℝ) (ha : a ∈ s) (hb : b ∈ s) : ‖V b - V a‖ ≤ C * ‖b-a‖ := by
    apply le_of_tendsto ((hlim b hb).sub (hlim a ha)).norm
    apply Eventually.of_forall
    intro n
    apply hs.norm_image_sub_le_of_norm_deriv_le (f := VN n) _ _ ha hb
    · intro t ht
      exact (hd n t ht).choose_spec.2.differentiableAt
    · intro t ht
      obtain ⟨d, h₁, h₂⟩ := hd n t ht
      rw [h₂.deriv]
      exact h₁
  have hVC : ContinuousOn V s := by
    let K : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
    have hL : LipschitzOnWith K V s := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      simpa only [dist_eq_norm] using (hdist y x hy hx).trans
        (mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg (x-y)))
    exact hL.continuousOn
  intro t ht
  apply continuousWithinAt_of_coercive_tails ht U V UN VN hc (hVC t ht)
    (fun n => huc n t ht) ?_ ?_ ?_
  · intro n
    exact (hd n t ht).choose_spec.2.continuousAt.continuousWithinAt
  · intro n r hr
    have hdiff (a : X → ℝ) (ha : Integrable a μ) :
        Integrable (fun x => a x - χ n x * a x) μ := ha.sub (cut_int _ ha n)
    change 0 ≤ U r - UN n r ∧ c * (U r - UN n r) ≤ V r - VN n r
    dsimp only [U, UN, V, VN]
    rw [← integral_sub (hui r hr) (cut_int _ (hui r hr) n),
      ← integral_sub (hvi r hr) (cut_int _ (hvi r hr) n), ← integral_const_mul]
    refine ⟨integral_nonneg ?_, integral_mono ((hdiff _ (hui r hr)).const_mul c)
      (hdiff _ (hvi r hr)) ?_⟩
    · intro x
      change 0 ≤ u r x - χ n x * u r x
      rw [← one_sub_mul]
      exact mul_nonneg (sub_nonneg.mpr (hc₁ n x)) (hco r hr x).1
    · intro x
      change c * (u r x - χ n x * u r x) ≤ v r x - χ n x * v r x
      rw [← one_sub_mul, ← one_sub_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hco r hr x).2 (sub_nonneg.mpr (hc₁ n x))
  · intro δ hδ
    have h := Metric.tendsto_nhds.mp ((tendsto_const_nhds (x := V t)).sub (hlim t ht)) δ hδ
    obtain ⟨n,hn⟩ := h.exists
    rw [sub_self, dist_zero_right, Real.norm_eq_abs] at hn
    exact ⟨n,(le_abs_self _).trans_lt hn⟩
end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.continuous_energy_of_cutoff_derivative
