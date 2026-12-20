import Corrected

/-!
# Uniform bound for the regular coefficient of the transverse column

After the cancellation in `Corrected.regular_product`, the two terms
with a factor J are bounded by contraction. The remaining numerator
has at most three factors, including the derivatives of J.
-/

namespace Cusp.BracketBound

open Column Column.Dir Corrected
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : Coeff ι E} {M : ℝ}

/-- Only the dimension of the transverse space and the primitive bound
enter the constant. -/
def C (ι : Type*) [Fintype ι] (M : ℝ) : ℝ :=
  2 * M + (5 + 2 * Fintype.card ι) * M ^ 2 + (1 + Fintype.card ι) * M ^ 3

theorem C_nonneg (ι : Type*) [Fintype ι] (hM : 1 ≤ M) : 0 ≤ C ι M := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  unfold C
  positivity

omit [NormedSpace ℝ E] in
theorem sum_le (f : ι → E) {L : ℝ} (hf : ∀ i, ‖f i‖ ≤ L) :
    ‖∑ i, f i‖ ≤ Fintype.card ι * L := by
  calc
    _ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : ι, L := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp

omit [Fintype ι] in
theorem along_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hM : 0 ≤ M) (hσ : |c.σ| ≤ M) {f : Dir ι → F} (hf : ∀ ν, ‖f ν‖ ≤ M) :
    ‖c.along f‖ ≤ M + M * M := by
  refine (norm_add_le _ _).trans (add_le_add (hf t) ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul hσ (hf a) (norm_nonneg _) hM

theorem tangential_le (hM : 0 ≤ M) (hσ : |c.σ| ≤ M) (hD : ∀ i, ‖c.D i‖ ≤ M)
    {f : Dir ι → E} (hf : ∀ ν, ‖f ν‖ ≤ M) :
    ‖tangential c f‖ ≤ M + M * M + Fintype.card ι * (M * M) := by
  refine (norm_add_le _ _).trans (add_le_add (along_le hM hσ hf) (sum_le _ ?_))
  intro i
  exact ((c.D i).le_opNorm _).trans (mul_le_mul (hD i) (hf (y i)) (norm_nonneg _) hM)

variable {dV dR : Dir ι → E} {dJ : Dir ι → ℝ}

theorem numerator_le (hM : 0 ≤ M) (hA : ‖c.M‖ ≤ M) (hσ : |c.σ| ≤ M)
    (hD : ∀ i, ‖c.D i‖ ≤ M) (hR : ‖c.R‖ ≤ M)
    (hdR : ∀ ν, ‖dR ν‖ ≤ M) (hdJ : ∀ ν, |dJ ν| ≤ M) :
    ‖numerator c dR dJ‖ ≤
      M * M + (M + M * M) * M + Fintype.card ι * (M * (M * M)) := by
  have hj : ∀ ν, ‖dJ ν‖ ≤ M := fun ν => by rw [Real.norm_eq_abs]; exact hdJ ν
  refine (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (sum_le _ ?_))
  · exact (c.M.le_opNorm _).trans (mul_le_mul hA (hdR a) (norm_nonneg _) hM)
  · rw [norm_smul]
    exact mul_le_mul (along_le hM hσ hj) hR (norm_nonneg _) (by positivity)
  · intro i
    rw [norm_smul]
    exact mul_le_mul (hj (y i)) (((c.D i).le_opNorm _).trans
      (mul_le_mul (hD i) hR (norm_nonneg _) hM)) (norm_nonneg _) hM

/-- This estimate also holds at J = 0. -/
theorem bound_closed (hM : 1 ≤ M) (hJ : 0 ≤ c.J) (hi : c.J ≤ 1)
    (hA : ‖c.M‖ ≤ M) (hσ : |c.σ| ≤ M) (hD : ∀ i, ‖c.D i‖ ≤ M) (hR : ‖c.R‖ ≤ M)
    (hdV : ∀ ν, ‖dV ν‖ ≤ M) (hdR : ∀ ν, ‖dR ν‖ ≤ M) (hdJ : ∀ ν, |dJ ν| ≤ M) :
    ‖bracket c dV dR dJ‖ ≤ C ι M := by
  have hm : 0 ≤ M := zero_le_one.trans hM
  have contract (v : E) : ‖c.J • v‖ ≤ ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hJ]
    exact mul_le_of_le_one_left (norm_nonneg _) hi
  have hv : ‖c.JL dV‖ ≤ M * M + (M + M * M + Fintype.card ι * (M * M)) := by
    rw [JL_eq]
    exact (norm_add_le _ _).trans (add_le_add
      ((c.M.le_opNorm _).trans (mul_le_mul hA (hdV a) (norm_nonneg _) hm))
      ((contract _).trans (tangential_le hm hσ hD hdV)))
  unfold bracket
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add ((contract _).trans hv)
      ((contract _).trans (tangential_le hm hσ hD hdR))))
    (numerator_le hm hA hσ hD hR hdR hdJ)).trans ?_)
  unfold C
  exact le_of_eq (by ring)

theorem bound (hM : 1 ≤ M) (hJ : 0 < c.J) (hi : c.J ≤ 1)
    (hA : ‖c.M‖ ≤ M) (hσ : |c.σ| ≤ M) (hD : ∀ i, ‖c.D i‖ ≤ M) (hR : ‖c.R‖ ≤ M)
    (hdV : ∀ ν, ‖dV ν‖ ≤ M) (hdR : ∀ ν, ‖dR ν‖ ≤ M) (hdJ : ∀ ν, |dJ ν| ≤ M) :
    ‖bracket c dV dR dJ‖ ≤ C ι M :=
  bound_closed hM hJ.le hi hA hσ hD hR hdV hdR hdJ

end
end Cusp.BracketBound
