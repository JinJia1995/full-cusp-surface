import LowerRows

/-!
# Bounds for the two regular lower order rows

First estimate Z, Y and the change T of the coefficients with the
unweighted norm of the graph increment. For the differentiated rows
we add the norm of the five raw errors and the sum-of-squares norm of
the transverse derivatives. Neither estimate divides by the spacing.
-/

namespace Cusp.StripNorm
open Frame Column LocalOperator
noncomputable section

def lowerZCost (ι : Type*) [Fintype ι] (L : ℝ) :=
  L + (Fintype.card ι : ℝ) * (L * (1 + L))

def lowerDriftCost (ι : Type*) [Fintype ι] (L : ℝ) :=
  L + L * L + (Fintype.card ι : ℝ) * (L * L)

def rowZCost (ι : Type*) [Fintype ι] (L : ℝ) :=
  (Fintype.card ι : ℝ) * (L * (1 + L)) + changeCost ι L + L * changeCost ι L +
    (Fintype.card ι : ℝ) * (L * lowerZCost ι L)

def rowYCost (ι : Type*) [Fintype ι] (L : ℝ) :=
  L * lowerZCost ι L + (1 + L) + lowerDriftCost ι L

def rowCost (ι : Type*) [Fintype ι] (L : ℝ) :=
  max (max (lowerZCost ι L) (1 + L))
    (max (max (rowZCost ι L) (rowYCost ι L)) (changeCost ι L))

theorem rowCost_nonneg (ι : Type*) [Fintype ι] {L : ℝ} (h : 1 ≤ L) :
    0 ≤ rowCost ι L :=
  (add_nonneg zero_le_one (zero_le_one.trans h)).trans
    ((le_max_right _ _).trans (le_max_left _ _))

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Coeff ι E} {A B : LocalEnergy.Form E} {δ : Dir ι → Change ι E} {L R : ℝ}

omit [NormedSpace ℝ E] in
theorem lower_k (w : Q ι E) (hw : ‖w‖ ≤ R) (i : ι) :
    |(column w).k i| ≤ 1 * R := by
  rw [one_mul, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm w.2.1.2 i).trans ((norm_snd_le w.2.1).trans
    ((norm_fst_le w.2).trans ((norm_snd_le w).trans hw)))

theorem LowerBounds.columns (h : LowerBounds c A B δ L) (w : Q ι E) (hw : ‖w‖ ≤ R) :
    ‖c.Z (column w)‖ ≤ lowerZCost ι L * R ∧
      (∀ i, ‖c.Y (column w) i‖ ≤ (1 + L) * R) ∧
      ∀ n, ‖c.T (column w) (δ n)‖ ≤ changeCost ι L * R := by
  have hv : ‖(column w).v‖ ≤ 1 * R := by
    rw [one_mul]
    exact (norm_fst_le w.2.2).trans ((norm_snd_le w.2).trans ((norm_snd_le w).trans hw))
  have hy (i : ι) : ‖c.Y (column w) i‖ ≤ (1 + L) * R := by
    have hi : ‖(column w).w i‖ ≤ 1 * R := by
      rw [one_mul]
      exact (norm_le_pi_norm w.2.2.2 i).trans ((norm_snd_le w.2.2).trans
        ((norm_snd_le w.2).trans ((norm_snd_le w).trans hw)))
    simpa only [mul_one, Coeff.Y] using sub_bound hi (scalar_bound h.slope (lower_k w hw i))
  refine ⟨?_, hy, ?_⟩
  · simpa only [mul_one, Coeff.Z, lowerZCost] using
      add_bound (map_bound h.normal hv) (sum_bound fun i => map_bound (h.shift i) (hy i))
  · intro n
    have hc (i : ι) : ‖c.C i (δ n).V‖ ≤ L * L :=
      ((c.C i).le_opNorm _).trans (mul_le_mul (h.shift i) (h.dV n)
        (norm_nonneg _) (zero_le_one.trans h.one))
    have hs (i : ι) := sub_bound (map_bound (h.dC n i) (hy i))
      (scalar_bound (hc i) (lower_k w hw i))
    simpa only [mul_one, Coeff.T, changeCost] using
      add_bound (map_bound (h.dM n) hv) (sum_bound hs)

theorem LowerBounds.drift_norm (h : LowerBounds c A B δ L) :
    ‖c.D₀ (fun n => (δ n).V)‖ ≤ lowerDriftCost ι L := by
  have hv (d : Dir ι) : ‖(δ d).V‖ ≤ L * 1 := by rw [mul_one]; exact h.dV d
  have hs := add_bound (hv .t) (smul_bound h.speed (hv .a))
  have hy := sum_bound fun i => smul_bound (h.drift i) (hv (.y i))
  simpa only [Coeff.D₀, Coeff.along, lowerDriftCost, mul_one] using sub_bound hs hy

theorem LowerBounds.error_norm (h : LowerBounds c A B δ L) (r : Errors ι E)
    (hr : Real.sqrt (rawSquare r) ≤ R) (i : ι) :
    ‖c.ehat r i‖ ≤ (1 + L) * R := by
  have hw : ‖r.w i‖ ≤ 1 * R := by
    rw [one_mul]
    exact (norm_le_pi_norm r.w i).trans
      ((Real.le_sqrt_of_sq_le ((array_sq r.w).trans (rawSquare_w r))).trans hr)
  have hk : |r.k i| ≤ 1 * R := by
    rw [one_mul, ← Real.norm_eq_abs]
    exact (norm_le_pi_norm r.k i).trans
      ((Real.le_sqrt_of_sq_le ((array_sq r.k).trans (rawSquare_k r))).trans hr)
  simpa only [mul_one, Coeff.ehat] using sub_bound hw (scalar_bound h.slope hk)

theorem LowerBounds.row_norms (h : LowerBounds c A B δ L)
    (w : Q ι E) (v : ι → Q ι E) (r : Errors ι E)
    (hw : ‖w‖ ≤ R) (hr : Real.sqrt (rawSquare r) ≤ R)
    (hv : Real.sqrt (Equivalence.sq v) ≤ R) :
    ‖rowZ c (column w) (fun i => column (v i)) r δ‖ ≤ rowZCost ι L * R ∧
      ∀ i, ‖rowY c (column w) (fun j => column (v j)) r δ i‖ ≤ rowYCost ι L * R := by
  have hz (i : ι) := (h.columns (v i) ((norm_le_pi_norm v i).trans
    ((Real.le_sqrt_of_sq_le (array_sq v)).trans hv))).1
  have ht := (h.columns w hw).2.2
  have he := h.error_norm r hr
  constructor
  · have hc := sum_bound fun i => map_bound (h.shift i) (he i)
    have hd := sum_bound fun i => map_bound (h.transverse i) (hz i)
    exact sub_bound (add_bound (add_bound hc (ht .t)) (smul_bound h.speed (ht .a))) hd
  · intro i
    have hp : ‖-c.P (c.Z (column (v i)))‖ ≤ L * lowerZCost ι L * R := by
      rw [norm_neg]
      exact map_bound h.proj (hz i)
    simpa only [rowY, rowYCost, mul_one] using
      sub_bound (add_bound hp (he i)) (scalar_bound h.drift_norm (lower_k w hw i))

theorem LowerBounds.rows (h : LowerBounds c A B δ L)
    (w : Q ι E) (v : ι → Q ι E) (r : Errors ι E) :
    let u := column w
    let du := fun i => column (v i)
    let R := ‖w‖ + Real.sqrt (rawSquare r) + Real.sqrt (Equivalence.sq v)
    ‖c.Z u‖ ≤ rowCost ι L * ‖w‖ ∧
      (∀ i, ‖c.Y u i‖ ≤ rowCost ι L * ‖w‖) ∧
      ‖rowZ c u du r δ‖ ≤ rowCost ι L * R ∧
      (∀ i, ‖rowY c u du r δ i‖ ≤ rowCost ι L * R) ∧
      ‖c.T u (δ .a)‖ ≤ rowCost ι L * ‖w‖ := by
  let R := ‖w‖ + Real.sqrt (rawSquare r) + Real.sqrt (Equivalence.sq v)
  have hw : ‖w‖ ≤ R := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hr : Real.sqrt (rawSquare r) ≤ R := (le_add_of_nonneg_left (norm_nonneg _)).trans
    (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hv : Real.sqrt (Equivalence.sq v) ≤ R :=
    le_add_of_nonneg_left (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  have hR := (norm_nonneg _).trans hw
  obtain ⟨hz,hy,ht⟩ := h.columns w le_rfl
  obtain ⟨hZ,hY⟩ := h.row_norms w v r hw hr hv
  have hu : max (lowerZCost ι L) (1 + L) ≤ rowCost ι L := le_max_left _ _
  have hd : max (max (rowZCost ι L) (rowYCost ι L)) (changeCost ι L) ≤ rowCost ι L :=
    le_max_right _ _
  have hb := (le_max_left _ _).trans hd
  exact ⟨hz.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hu) (norm_nonneg _)),
    fun i => (hy i).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hu) (norm_nonneg _)),
    hZ.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hb) hR),
    fun i => (hY i).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hb) hR),
    (ht .a).trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hd) (norm_nonneg _))⟩

end
end Cusp.StripNorm
