import Coupling
import Equivalence

/-!
# Uniform bounds for the two local terms at top order

We measure each input by the maximum of the state, transverse and
ratio norms. The factor J in kᵢ = J (kᵢ/J) bounds each slope by this
same size. In the bracket term the label equation recovers kᵢ/J
directly. The constants therefore require no positive lower bound on J.
-/
namespace Cusp.LocalOperator

open Column Column.Dir Coupling Corrected
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Bounds (c : Coeff ι E) (δ : Dir ι → Change ι E) (M : ℝ) : Prop where
  normal : ‖c.M‖ ≤ M
  speed : |c.σ| ≤ M
  slope : ‖c.V‖ ≤ M
  polar : ‖c.R‖ ≤ M
  shift : ∀ i, ‖c.C i‖ ≤ M
  transverse : ∀ i, ‖c.D i‖ ≤ M
  dM : ∀ d, ‖(δ d).M‖ ≤ M
  dC : ∀ d i, ‖(δ d).C i‖ ≤ M
  dV : ∀ d, ‖(δ d).V‖ ≤ M

section Estimates
variable {r s A B : ℝ} {x y : E}

omit [NormedSpace ℝ E] in
theorem add_bound (hx : ‖x‖ ≤ A * r) (hy : ‖y‖ ≤ B * r) :
    ‖x + y‖ ≤ (A + B) * r := by
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

omit [NormedSpace ℝ E] in
theorem sub_bound (hx : ‖x‖ ≤ A * r) (hy : ‖y‖ ≤ B * r) :
    ‖x - y‖ ≤ (A + B) * r := by
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

omit [NormedSpace ℝ E] in
theorem sum_bound [Fintype ι] {v : ι → E} (hv : ∀ i, ‖v i‖ ≤ A * r) :
    ‖∑ i, v i‖ ≤ ((Fintype.card ι : ℝ) * A) * r := by
  have h := (norm_sum_le Finset.univ v).trans
    (Finset.sum_le_sum (fun i _ => hv i))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using h

theorem map_bound {P : E →L[ℝ] E} (hP : ‖P‖ ≤ A) (hx : ‖x‖ ≤ B * r) :
    ‖P x‖ ≤ A * B * r := by
  rw [mul_assoc]
  exact (P.le_opNorm x).trans (mul_le_mul hP hx (norm_nonneg _) ((norm_nonneg _).trans hP))

theorem smul_bound (hs : |s| ≤ A) (hx : ‖x‖ ≤ B * r) :
    ‖s • x‖ ≤ A * B * r := by
  rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul hs hx (norm_nonneg _) ((abs_nonneg _).trans hs)

theorem scalar_bound (hx : ‖x‖ ≤ A) (hs : |s| ≤ B * r) :
    ‖s • x‖ ≤ A * B * r := by
  rw [norm_smul, Real.norm_eq_abs, mul_comm |s|, mul_assoc]
  exact mul_le_mul hx hs (abs_nonneg _) ((norm_nonneg _).trans hx)

end Estimates

variable [Fintype ι] {c : Coeff ι E} {u : Data ι E} {δ : Dir ι → Change ι E}
  {L : Pieces ι E} {G : E} {M K : ℝ}

def size (c : Coeff ι E) (u : Data ι E) := ‖(u.v, u.w, Equivalence.ratio c u)‖

def changeCost (ι : Type*) [Fintype ι] (M : ℝ) :=
  M + (Fintype.card ι : ℝ) * (M * (1 + M) + M * M)

def stateCost (ι : Type*) [Fintype ι] (M : ℝ) :=
  let T := changeCost ι M
  M * (M + (Fintype.card ι : ℝ) * (M * M)) + M * T +
    M * (T + M * T + (Fintype.card ι : ℝ) * (M * T))

def cost (ι : Type*) [Fintype ι] (M K : ℝ) :=
  max (stateCost ι M) (M * M + M * M + K)

theorem cost_pos (ι : Type*) [Fintype ι] (hM : 1 ≤ M) (hK : 0 ≤ K) :
    0 < cost ι M K := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  exact lt_of_lt_of_le (show 0 < M * M + M * M + K by positivity) (le_max_right _ _)

theorem ratio_bound (c : Coeff ι E) (u : Data ι E) (i : ι) :
    |u.k i / c.J| ≤ size c u := by
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm (Equivalence.ratio c u) i).trans
    ((norm_snd_le (u.w, Equivalence.ratio c u)).trans
      (norm_snd_le (u.v, u.w, Equivalence.ratio c u)))

theorem slope_bound (u : Data ι E) (hJ : 0 < c.J) (hj : c.J ≤ 1) (i : ι) :
    |u.k i| ≤ size c u := by
  have h := mul_le_mul_of_nonneg_right ((abs_of_pos hJ).le.trans hj) (abs_nonneg (u.k i / c.J))
  rw [one_mul, ← abs_mul, mul_div_cancel₀ _ hJ.ne'] at h
  exact h.trans (ratio_bound c u i)

/-- The coefficient derivative in Z consists of the derivative of M
and two contributions from each transverse direction. -/
theorem change_bound (h : Bounds c δ M) (u : Data ι E)
    (hJ : 0 < c.J) (hj : c.J ≤ 1) (d : Dir ι) :
    ‖c.T u (δ d)‖ ≤ changeCost ι M * size c u := by
  have hv : ‖u.v‖ ≤ 1 * size c u := by
    rw [one_mul]
    exact norm_fst_le (u.v, u.w, Equivalence.ratio c u)
  have hw (i : ι) : ‖u.w i‖ ≤ 1 * size c u := by
    rw [one_mul]
    exact (norm_le_pi_norm u.w i).trans ((norm_fst_le (u.w, Equivalence.ratio c u)).trans
      (norm_snd_le (u.v, u.w, Equivalence.ratio c u)))
  have hk (i : ι) : |u.k i| ≤ 1 * size c u := by
    rw [one_mul]
    exact slope_bound u hJ hj i
  have hy (i : ι) : ‖c.Y u i‖ ≤ (1 + M) * size c u := by
    simpa only [mul_one, Coeff.Y] using sub_bound (hw i) (scalar_bound h.slope (hk i))
  have hc (i : ι) : ‖c.C i (δ d).V‖ ≤ M * M :=
    ((c.C i).le_opNorm _).trans (mul_le_mul (h.shift i) (h.dV d)
      (norm_nonneg _) ((norm_nonneg _).trans h.slope))
  have hs (i : ι) : ‖(δ d).C i (c.Y u i) - u.k i • c.C i (δ d).V‖ ≤
      (M * (1 + M) + M * M) * size c u := by
    simpa only [mul_one] using sub_bound (map_bound (h.dC d i) (hy i))
      (scalar_bound (hc i) (hk i))
  simpa only [mul_one, Coeff.T, changeCost] using
    add_bound (map_bound (h.dM d) hv) (sum_bound hs)

theorem state_bound (h : Bounds c δ M) (hM : 1 ≤ M) (hJ : 0 < c.J) (hj : c.J ≤ 1)
    (hv : ‖L.v‖ ≤ M * size c u) (hc : ∀ i, ‖L.compat i‖ ≤ M * size c u) :
    ‖localZ c u δ L‖ ≤ stateCost ι M * size c u := by
  have ht := change_bound h u hJ hj
  have hi := map_bound h.normal (add_bound hv (sum_bound fun i => map_bound (h.shift i) (hc i)))
  have hd := add_bound (add_bound (ht t) (smul_bound h.speed (ht a)))
    (sum_bound fun i => map_bound (h.transverse i) (ht (y i)))
  have h1 : |c.J| ≤ M := (abs_of_pos hJ).le.trans (hj.trans hM)
  simpa only [localZ, imageZ, stateCost] using
    add_bound (add_bound hi (map_bound h.normal (ht a))) (smul_bound h1 hd)

theorem corrected_bound (h : Bounds c δ M)
    (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0) (hw : ∀ i, c.ℓ (u.w i) = 0)
    (hG : ‖G‖ ≤ K) (hc : ∀ i, ‖L.compat i‖ ≤ M * size c u)
    (hk : ∀ i, |L.k i| ≤ M * size c u) (i : ι) :
    ‖localB c u G L i‖ ≤ (M * M + M * M + K) * size c u := by
  have hb : |c.ℓ (B c u i)| ≤ 1 * size c u := by
    rw [one_mul, ← abs_neg, ← recover_ratio c u i hR hV (hw i)]
    exact ratio_bound c u i
  have hi := sub_bound (map_bound h.normal (hc i)) (scalar_bound h.polar (hk i))
  simpa only [mul_one, localB, imageB] using add_bound hi (scalar_bound hG hb)

/-- A single constant for both local columns. It is independent of the
derivative word, the number of time derivatives and the minimum spacing. -/
theorem bounds (h : Bounds c δ M) (hM : 1 ≤ M) (hJ : 0 < c.J) (hj : c.J ≤ 1)
    (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0) (hw : ∀ i, c.ℓ (u.w i) = 0)
    (hG : ‖G‖ ≤ K) (hv : ‖L.v‖ ≤ M * size c u)
    (hc : ∀ i, ‖L.compat i‖ ≤ M * size c u) (hk : ∀ i, |L.k i| ≤ M * size c u) :
    ‖localZ c u δ L‖ ≤ cost ι M K * size c u ∧
      ∀ i, ‖localB c u G L i‖ ≤ cost ι M K * size c u := by
  have h0 : 0 ≤ size c u := norm_nonneg _
  have h2 : stateCost ι M ≤ cost ι M K := le_max_left _ _
  have h3 : M * M + M * M + K ≤ cost ι M K := le_max_right _ _
  exact ⟨(state_bound h hM hJ hj hv hc).trans (mul_le_mul_of_nonneg_right h2 h0),
    fun i => (corrected_bound h hR hV hw hG hc hk i).trans (mul_le_mul_of_nonneg_right h3 h0)⟩

end
end Cusp.LocalOperator
