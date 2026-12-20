import Continuation
import Mathlib.Analysis.NormedSpace.HahnBanach.Extension

/-!
# Time increments of the low derivatives in Section 11

For each pair of times choose one norming functional for the increment.
It stays fixed on that interval, so the scalar comparison applies to its
composition with the path. This uses only right derivatives and also
works for normed spaces whose norm is not differentiable.
-/
namespace Cusp.Time
open Set
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c A L u v : ℝ} {μ : ℝ → ℝ} {f : ℝ → E}

/-- Restrict the clock to an arbitrary closed subinterval. -/
theorem Clock.restrict (w : Clock μ a b c) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    Clock μ u v c :=
  ⟨huv, w.rate, w.cont.mono (Icc_subset_Icc hau hvb),
    fun t ht => w.pos t ⟨hau.trans ht.1, ht.2.trans hvb⟩,
    Hierarchy.clock_le_one w ⟨hau, huv.trans hvb⟩,
    fun t ht => w.falls t ⟨hau.trans ht.1, ht.2.trans_le hvb⟩⟩

/-- The scalar path has the same increment in absolute value and inherits
the pointwise derivative bound. No nonzero increment is required. -/
theorem dual_path {B : ℝ → ℝ} (u v : ℝ) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧ ‖d‖ ≤ B t) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧
      (∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt g d (Ici t) t ∧ |d| ≤ B t) ∧
      ‖f v - f u‖ = |g v - g u| := by
  obtain ⟨φ,hφ,he⟩ := exists_dual_vector'' ℝ (f v - f u)
  change φ (f v - f u) = ‖f v - f u‖ at he
  refine ⟨φ ∘ f, φ.continuous.comp_continuousOn hf, ?_, ?_⟩
  · intro t ht
    obtain ⟨d,hder,hb⟩ := hd t ht
    refine ⟨φ d, φ.hasFDerivAt.comp_hasDerivWithinAt t hder, ?_⟩
    rw [← Real.norm_eq_abs]
    exact (φ.le_opNorm d).trans ((mul_le_of_le_one_left (norm_nonneg d) hφ).trans hb)
  · rw [Function.comp_apply, Function.comp_apply, ← map_sub, he, abs_of_nonneg (norm_nonneg _)]

/-- Keep both endpoint values of the square root. This estimate is
uniform up to the end of every regular interval. -/
theorem Clock.point (w : Clock μ a b c) (hA : 0 ≤ A) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧
      ‖d‖ ≤ A * μ t ^ (-(1 : ℝ)/2))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ‖f v - f u‖ ≤ (2*A/c) * (Real.sqrt (μ u) - Real.sqrt (μ v)) := by
  obtain ⟨g,hg,dg,he⟩ := dual_path (B := fun t => A * μ t ^ (-(1 : ℝ)/2)) u v hf hd
  rw [he]
  exact Continuation.half_increment (w.restrict hau huv hvb) hA
    (hg.mono (Icc_subset_Icc hau hvb)) (fun t ht => dg t ⟨hau.trans ht.1, ht.2.trans_le hvb⟩)

/-- Equivalent input for estimates obtained by removing the density J. -/
theorem Clock.point_div (w : Clock μ a b c) (hA : 0 ≤ A) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧
      ‖d‖ ≤ A / Real.sqrt (μ t))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    ‖f v - f u‖ ≤ (2*A/c) * (Real.sqrt (μ u) - Real.sqrt (μ v)) := by
  refine w.point hA hf ?_ hau huv hvb
  intro t ht
  obtain ⟨d,hder,hb⟩ := hd t ht
  refine ⟨d,hder,?_⟩
  rw [neg_div, Real.rpow_neg (w.pos t (Ico_subset_Icc_self ht)).le,
    ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  exact hb

theorem Clock.point_uniform (w : Clock μ a b c) (hA : 0 ≤ A) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧
      ‖d‖ ≤ A * μ t ^ (-(1 : ℝ)/2))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) : ‖f v - f u‖ ≤ 2*A/c := by
  refine (w.point hA hf hd hau huv hvb).trans (mul_le_of_le_one_right
    (div_nonneg (mul_nonneg zero_le_two hA) w.rate.le) ?_)
  exact (sub_le_self _ (Real.sqrt_nonneg _)).trans
    (Real.sqrt_le_one.mpr (w.restrict hau huv hvb).initial)

/-- The bound at the entrance is counted only once. -/
theorem Clock.point_initial (w : Clock μ a b c) (hA : 0 ≤ A) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧
      ‖d‖ ≤ A * μ t ^ (-(1 : ℝ)/2))
    {I : ℝ} (hi : ‖f a‖ ≤ I) (hv : v ∈ Icc a b) : ‖f v‖ ≤ I + 2*A/c := by
  have hinc := w.point_uniform hA hf hd le_rfl hv.1 hv.2
  calc
    ‖f v‖ = ‖f a + (f v - f a)‖ := by rw [add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add hi hinc)

/-- Only the drop between these two times needs to be bounded. -/
theorem Clock.point_holder (w : Clock μ a b c) (hA : 0 ≤ A) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧
      ‖d‖ ≤ A * μ t ^ (-(1 : ℝ)/2))
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hdrop : μ u - μ v ≤ L * (v-u)) :
    ‖f v - f u‖ ≤ (2*A/c) * Real.sqrt (L * (v-u)) := by
  obtain ⟨g,hg,dg,he⟩ := dual_path (B := fun t => A * μ t ^ (-(1 : ℝ)/2)) u v hf hd
  rw [he]
  exact Continuation.half_holder (w.restrict hau huv hvb) hA
    (hg.mono (Icc_subset_Icc hau hvb)) (fun t ht => dg t ⟨hau.trans ht.1, ht.2.trans_le hvb⟩)
    hdrop

/-- A Lipschitz spacing gives the one-half Hölder estimate for either
ordering of the two times, with no lower bound on the final spacing. -/
theorem Clock.point_lipschitz (w : Clock μ a b c) (hA : 0 ≤ A) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ d, HasDerivWithinAt f d (Ici t) t ∧
      ‖d‖ ≤ A * μ t ^ (-(1 : ℝ)/2))
    {K : ℝ≥0} (hl : LipschitzOnWith K μ (Icc a b)) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ‖f v - f u‖ ≤ (2*A/c) * Real.sqrt (K * |v-u|) := by
  have aux (r s : ℝ) (hr : r ∈ Icc a b) (hs : s ∈ Icc a b) (hrs : r ≤ s) :
      ‖f s - f r‖ ≤ (2*A/c) * Real.sqrt (K * |s-r|) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hrs)]
    refine w.point_holder hA hf hd hr.1 hrs hs.2 ?_
    have hb := hl.dist_le_mul r hr s hs
    rw [Real.dist_eq, dist_comm r s, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hrs)] at hb
    exact (le_abs_self _).trans hb
  rcases le_total u v with huv | hvu
  · exact aux u v hu hv huv
  · rw [norm_sub_rev, abs_sub_comm]
    exact aux v u hv hu hvu

end Cusp.Time
