import GeometryCost
import SliceData

/-!
# Summing the geometric coefficient cost

Compare the two square densities with the strip density of the same
derivative word. The strip energy then pays for all words at once.
The constant is independent of the number of words in the subset.
-/

namespace Cusp.GeometryCost

open MeasureTheory Column Geometric Frame GeoBounds Chain

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse spacing term at the last order is nonnegative and can
be dropped in this comparison. -/
theorem density_le {J : ℝ} (hJ : 0 ≤ J) (N n : ℕ) (q : Q ι E) (p : ℝ) :
    ‖q - πH ι E q‖^2 + J * ‖H ι E q‖^2 ≤ StripNorm.density N n J q p := by
  unfold StripNorm.density
  refine (add_le_add (StripNorm.geometry_sq q p)
    (mul_le_mul_of_nonneg_left (StripNorm.state_sq q) hJ)).trans ?_
  refine le_add_of_nonneg_right ?_
  split
  · exact div_nonneg (Equivalence.sq_nonnegative _) hJ
  · exact le_rfl

variable {κ D Ω T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {P : Slice.Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u : T → D → Q ι E} {f : T → D → ℝ}
  {K B C : ℝ} {c : T → Ω → Coeff ι E} {δ : T → Ω → Dir ι → Variation ι E}
  {A : T → Ω → Forms ι E}

/-- The integrand is already a sum of absolute values. -/
theorem integral_le (h : StripNorm.Energy m P d N e t X u f)
    (hs : ∀ s, Setup (P.J s) (c s) (δ s) (A s) K B C)
    (hr : ∀ s, Regular (c s) (δ s) (A s)) (α : List κ) (s : T) :
    (∫ z, total (A s z) (c s z) (δ s z) (mixed e α (u s) (X s z)) ∂m) ≤
      multiplier ι K B C * P.μ s ^ (-1/2 : ℝ) *
        ∫ z, StripNorm.term P N e X u f α s z ∂m := by
  have hd := mul_nonneg (multiplier_nonneg ι (hs s).hK (hs s).hB (hs s).hC)
    (Real.rpow_pos_of_pos (P.pos s) (-1/2)).le
  have hc := (hr s).total_continuous (h.continuous α s)
  rw [← integral_const_mul]
  refine integral_mono (Spatial.integrable_slice m hc)
    ((Spatial.integrable_slice m (h.term_cont α s)).const_mul _) ?_
  intro z
  have hp := pointwise (hs s) (P.pos s) (P.small s) (P.lo s) z (mixed e α (u s) (X s z))
  rw [abs_of_nonneg (total_nonneg _ _ _ _)] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (density_le ((P.pos s).le.trans (P.lo s z)) N α.length _ (mixed e α (f s) (X s z))) hd)

/-- Any subset may be selected after the coefficients and energy are fixed. -/
theorem sum_le (h : StripNorm.Energy m P d N e t X u f)
    (hs : ∀ s, Setup (P.J s) (c s) (δ s) (A s) K B C)
    (hr : ∀ s, Regular (c s) (δ s) (A s)) {S : Finset (List κ)}
    (hS : S ⊆ StripNorm.words κ N) (s : T) :
    (∑ α ∈ S, Slice.weight P d α.length (α.count t) s ^ 2 *
      ∫ z, total (A s z) (c s z) (δ s z) (mixed e α (u s) (X s z)) ∂m) ≤
      multiplier ι K B C * P.μ s ^ (-1/2 : ℝ) * P.F s ^ 2 := by
  have hd := mul_nonneg (multiplier_nonneg ι (hs s).hK (hs s).hB (hs s).hC)
    (Real.rpow_pos_of_pos (P.pos s) (-1/2)).le
  rw [← h.identity s, StripNorm.total, Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hS ?_)
  · refine Finset.sum_le_sum fun α _ => ?_
    rw [mul_left_comm (multiplier ι K B C * P.μ s ^ (-1/2 : ℝ))]
    exact mul_le_mul_of_nonneg_left (integral_le h hs hr α s) (sq_nonneg _)
  · intro α _ _
    exact mul_nonneg hd (mul_nonneg (sq_nonneg _)
      (integral_nonneg (StripNorm.Energy.term_pos s)))

theorem all_le (h : StripNorm.Energy m P d N e t X u f)
    (hs : ∀ s, Setup (P.J s) (c s) (δ s) (A s) K B C)
    (hr : ∀ s, Regular (c s) (δ s) (A s)) (s : T) :
    (∑ α ∈ StripNorm.words κ N, Slice.weight P d α.length (α.count t) s ^ 2 *
      ∫ z, total (A s z) (c s z) (δ s z) (mixed e α (u s) (X s z)) ∂m) ≤
      multiplier ι K B C * P.μ s ^ (-1/2 : ℝ) * P.F s ^ 2 :=
  sum_le h hs hr (Finset.Subset.refl _) s

end Cusp.GeometryCost
