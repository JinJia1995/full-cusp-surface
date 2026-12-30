import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Removing the derivative loss on the shrinking side strips

Iterated one-dimensional mean values suffice; neither mixed partial
commutation nor a Banach-valued Taylor remainder formula is needed.
For each word of length at most N we only need bounds at the entrance
and the crude estimate for the word followed by N time letters.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A H C a ε : ℝ} {N : ℕ}

private theorem motion {f v : ℝ → E} (hC : 0 ≤ C)
    (h : ∀ s ∈ Icc a (a+H), HasDerivAt f (v s) s)
    (bound : ∀ s ∈ Icc a (a+H), ‖v s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a (a+H)) :
    ‖f t - f a‖ ≤ C*H := by
  have hh := (convex_Icc (𝕜 := ℝ) a (a+H)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := v) (fun s hs => (h s hs).hasDerivWithinAt)
    bound (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (by linarith only [ht.2]) hC)

theorem chain_bound (hH : H ∈ Icc (0:ℝ) (1/2)) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (g : ℕ → ℝ → E)
    (step : ∀ k < N, ∀ s ∈ Icc a (a+H), HasDerivAt (g k) (g (k+1) s) s)
    (initial : ∀ k < N, ‖g k a‖ ≤ A)
    (last : ∀ s ∈ Icc a (a+H), ‖g N s‖ ≤ C) :
    ∀ t ∈ Icc a (a+H), ‖g 0 t‖ ≤ 2*A + C*H^N := by
  induction N generalizing g with
  | zero =>
    intro t ht
    rw [pow_zero,mul_one]
    exact (last t ht).trans (le_add_of_nonneg_left (by positivity))
  | succ N ih =>
    have lower := ih (fun k => g (k+1)) (fun k hk => step (k+1) (by omega))
      (fun k hk => initial (k+1) (by omega)) last
    intro t ht
    have h₀ := hH.1
    have mv := motion (by positivity : 0 ≤ 2*A+C*H^N) (step 0 (by omega)) lower ht
    have diff := (norm_sub_norm_le _ _).trans mv
    have size := mul_le_mul_of_nonneg_left hH.2 hA
    rw [pow_succ]
    linarith only [diff,size,initial 0 (by omega)]

/-- The bound at the top of the chain may blow up. Its price in the
drift of the original word is multiplied by the full Nth power of time. -/
theorem chain_drift (hH : H ∈ Icc (0:ℝ) (1/2)) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hN : 0 < N) (g : ℕ → ℝ → E)
    (step : ∀ k < N, ∀ s ∈ Icc a (a+H), HasDerivAt (g k) (g (k+1) s) s)
    (initial : ∀ k < N, ‖g k a‖ ≤ A)
    (last : ∀ s ∈ Icc a (a+H), ‖g N s‖ ≤ C)
    {t : ℝ} (ht : t ∈ Icc a (a+H)) :
    ‖g 0 t - g 0 a‖ ≤ 2*A*H + C*H^N := by
  cases N with
  | zero => omega
  | succ n =>
    have lower := chain_bound (N := n) hH hA hC (fun k => g (k+1))
      (fun k hk => step (k+1) (by omega)) (fun k hk => initial (k+1) (by omega)) last
    have h₀ := hH.1
    refine (motion (by positivity : 0 ≤ 2*A+C*H^n) (step 0 hN) lower ht).trans_eq ?_
    rw [pow_succ]
    ring

theorem time_gain (hN : 4 ≤ N) (he : ε ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C) :
    C/ε^(34*N+8) * (6*ε^50)^N ≤ C*6^N*ε^50 := by
  have hp := he.1
  rw [mul_pow,← pow_mul,div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < ε^(34*N+8))]
  have hpow := pow_le_pow_of_le_one hp.le he.2 (by omega : 50+(34*N+8) ≤ 50*N)
  calc
    _ = C*6^N*ε^(50*N) := by ring
    _ ≤ C*6^N*ε^(50+(34*N+8)) := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by rw [pow_add]; ring

/-- The physical horizon is six times ε^50. The estimate is uniform
even when the crude derivative bound changes with the chosen order. -/
theorem short_drift (hN : 4 ≤ N) (he : ε ∈ Ioc (0:ℝ) 1) (small : 6*ε^50 ≤ 1/2)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (g : ℕ → ℝ → E)
    (step : ∀ k < N, ∀ s ∈ Icc a (a+6*ε^50), HasDerivAt (g k) (g (k+1) s) s)
    (initial : ∀ k < N, ‖g k a‖ ≤ A)
    (last : ∀ s ∈ Icc a (a+6*ε^50), ‖g N s‖ ≤ C/ε^(34*N+8))
    {t : ℝ} (ht : t ∈ Icc a (a+6*ε^50)) :
    ‖g 0 t - g 0 a‖ ≤ (12*A + C*6^N)*ε^50 := by
  have hp := he.1
  have drift := chain_drift ⟨by positivity,small⟩ hA
    (by positivity : 0 ≤ C/ε^(34*N+8)) (by omega : 0 < N) g step initial last ht
  exact drift.trans ((add_le_add le_rfl (time_gain hN he hC)).trans_eq (by ring))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.short_drift
