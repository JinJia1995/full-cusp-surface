import FullCuspRegular

/-!
# Ordered derivative estimates in the two transverse variables

Products cost at most a factor of two for each letter of the word.
For division the cost is determined by the denominator bound and
its distance from zero. In particular these constants can be chosen
before the datum, including when the numerator vanishes identically.
-/
namespace Cusp.FullSine
open Set FullCover FullLeaves Chain
noncomputable section

structure Bounds (n : ℕ) (B : ℝ) (u : Angles → ℝ) : Prop where
  regular : ∀ β : List (Fin 2), β.length < n → Differentiable ℝ (mixed basis β u)
  size : ∀ β : List (Fin 2), β.length ≤ n → ∀ y, |mixed basis β u y| ≤ B

namespace Bounds
variable {n : ℕ} {B C μ ε : ℝ} {u v : Angles → ℝ}

theorem value (h : Bounds n B u) (y) : |u y| ≤ B := h.size [] (Nat.zero_le n) y

theorem nonneg (h : Bounds n B u) : 0 ≤ B := (abs_nonneg _).trans (h.value 0)

theorem relax (h : Bounds n B u) (le : B ≤ C) : Bounds n C u :=
  ⟨h.regular,fun w hw y => (h.size w hw y).trans le⟩

theorem zero (sz : ∀ y, |u y| ≤ B) : Bounds 0 B u := by
  refine ⟨fun _ h => (Nat.not_lt_zero _ h).elim,?_⟩
  intro β hb
  rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hb)]
  exact sz

theorem lower (h : Bounds (n+1) B u) : Bounds n B u :=
  ⟨fun w hw => h.regular w (hw.trans (Nat.lt_succ_self _)),
   fun w hw => h.size w (hw.trans (Nat.le_succ _))⟩

theorem diff (h : Bounds (n+1) B u) : Differentiable ℝ u :=
  h.regular [] (Nat.succ_pos _)

theorem step (h : Bounds (n+1) B u) (j : Fin 2) :
    Bounds n B (directional basis j u) :=
  ⟨fun w hw => h.regular (j::w) (Nat.succ_lt_succ hw),
   fun w hw => h.size (j::w) (Nat.succ_le_succ hw)⟩

theorem assemble (sz : ∀ y, |u y| ≤ B) (reg : Differentiable ℝ u)
    (step : ∀ j, Bounds n B (directional basis j u)) : Bounds (n+1) B u := by
  constructor
  · rintro (_|⟨j,w⟩) hw
    · exact reg
    · exact (step j).regular w (Nat.lt_of_succ_lt_succ hw)
  · rintro (_|⟨j,w⟩) hw
    · exact sz
    · exact (step j).size w (Nat.le_of_succ_le_succ hw)

theorem add (h : Bounds n B u) (k : Bounds n C v) :
    Bounds n (B+C) (fun y => u y + v y) := by
  induction n generalizing u v with
  | zero => exact zero (fun y => (abs_add_le _ _).trans (add_le_add (h.value y) (k.value y)))
  | succ n ih =>
    apply assemble (fun y => (abs_add_le _ _).trans (add_le_add (h.value y) (k.value y)))
      (h.diff.add k.diff)
    intro j
    have e : directional basis j (fun y => u y + v y) =
        fun y => directional basis j u y + directional basis j v y := by
      ext y
      unfold directional
      rw [fderiv_add (h.diff y) (k.diff y)]
      rfl
    rw [e]
    exact ih (h.step j) (k.step j)

theorem neg (h : Bounds n B u) : Bounds n B (fun y => -u y) := by
  induction n generalizing u with
  | zero => exact zero (fun y => by rw [abs_neg]; exact h.value y)
  | succ n ih =>
    apply assemble (fun y => by rw [abs_neg]; exact h.value y) h.diff.neg
    intro j
    have e : directional basis j (fun y => -u y) = fun y => -directional basis j u y := by
      ext y
      unfold directional
      rw [fderiv_neg]
      rfl
    rw [e]
    exact ih (h.step j)

theorem mul (h : Bounds n B u) (k : Bounds n C v) :
    Bounds n (2^n*B*C) (fun y => u y*v y) := by
  induction n generalizing u v with
  | zero =>
    apply zero
    intro y
    rw [abs_mul,pow_zero,one_mul]
    exact mul_le_mul (h.value y) (k.value y) (abs_nonneg _) h.nonneg
  | succ n ih =>
    apply assemble _ (h.diff.mul k.diff)
    · intro j
      have e : directional basis j (fun y => u y*v y) =
          fun y => u y*directional basis j v y + directional basis j u y*v y := by
        ext y
        unfold directional
        rw [fderiv_mul (h.diff y) (k.diff y)]
        simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
        ring
      rw [e,show (2:ℝ)^(n+1)*B*C = 2^n*B*C + 2^n*B*C by ring]
      exact (ih h.lower (k.step j)).add (ih (h.step j) k.lower)
    · intro y
      have le := one_le_pow₀ (show (1:ℝ) ≤ 2 by norm_num) (n := n+1)
      rw [abs_mul]
      exact mul_le_mul ((h.value y).trans (le_mul_of_one_le_left h.nonneg le)) (k.value y)
        (abs_nonneg _) (mul_nonneg (by positivity) h.nonneg)

def invCost (μ B : ℝ) : ℕ → ℝ
  | 0 => μ⁻¹
  | n+1 => μ⁻¹ + 2^n * (2^n * B * invCost μ B n) * invCost μ B n

theorem invCost_nonneg (hμ : 0 < μ) (hB : 0 ≤ B) (n : ℕ) : 0 ≤ invCost μ B n := by
  induction n with
  | zero => rw [invCost]; positivity
  | succ n ih => rw [invCost]; positivity

theorem inv (h : Bounds n B u) (hμ : 0 < μ) (low : ∀ y, μ ≤ |u y|) :
    Bounds n (invCost μ B n) (fun y => (u y)⁻¹) := by
  have size (y) : |(u y)⁻¹| ≤ μ⁻¹ := by
    rw [abs_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hμ (low y)
  have nz (y) : u y ≠ 0 := abs_pos.mp (hμ.trans_le (low y))
  induction n with
  | zero => exact zero size
  | succ n ih =>
    have k := ih h.lower
    have hb := h.nonneg
    have hk := k.nonneg
    apply assemble (fun y => (size y).trans (le_add_of_nonneg_right (by positivity)))
      (h.diff.inv nz)
    intro j
    have e : directional basis j (fun y => (u y)⁻¹) =
        fun y => -(directional basis j u y * (u y)⁻¹ * (u y)⁻¹) := by
      ext y
      unfold directional
      have comp := fderiv_comp y (differentiableAt_inv (nz y)) (h.diff y)
      change fderiv ℝ (Inv.inv ∘ u) y _ = _
      rw [comp,fderiv_inv' (nz y)]
      simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.neg_apply,
        ContinuousLinearMap.mulLeftRight_apply]
      ring
    rw [e]
    exact (((h.step j).mul k).mul k).neg.relax (le_add_of_nonneg_left (by positivity))

theorem smul_bound (h : Bounds n (B*ε) u) (k : Bounds n C v) :
    Bounds n ((2^n*B*C)*ε) (fun y => u y*v y) := by
  rw [show (2:ℝ)^n*B*C*ε = 2^n*(B*ε)*C by ring]
  exact h.mul k

theorem sum_bound (h : Bounds n (B*ε) u) (k : Bounds n (C*ε) v) :
    Bounds n ((B+C)*ε) (fun y => u y+v y) := by
  rw [add_mul]
  exact h.add k

theorem quotient_bound (h : Bounds n (B*ε) u) (k : Bounds n C v)
    (hμ : 0 < μ) (low : ∀ y, μ ≤ |v y|) :
    Bounds n ((2^n*B*invCost μ C n)*ε) (fun y => -u y / v y) := by
  simp only [div_eq_mul_inv]
  exact h.neg.smul_bound (k.inv hμ low)

end Bounds

#print axioms Bounds.quotient_bound

end
end Cusp.FullSine
