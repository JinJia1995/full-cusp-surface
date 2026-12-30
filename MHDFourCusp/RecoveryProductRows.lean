import MHDFourCusp.RecoveryProductSingleton

/-!
# Bounds on the actual pressure row errors

Apply the split estimates to all terms left by normal recovery.
The same density bounds the lower-order source in the recovery formula,
the reduced fine source, and the complete error needed in the rough rows.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

def nonlinearCost (N : ℕ) (U P : ℝ) := (2:ℝ)^N * (P*U)
def rowCost (N : ℕ) (U P : ℝ) := P + nonlinearCost N U P

def reducedCost (N : ℕ) (U P : ℝ) :=
  (P + P*U) + (nonlinearCost N U P + nonlinearCost N U P * U +
    (N:ℝ) * singleCost U P + nonlinearCost N U P)

variable {q : Chart} {N : ℕ} {m U P : ℝ} {x : Point} {α β : Word} {i : Index}
  {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem lower_le (q : Chart) (α : Word) (x : Point) :
    ‖lower q α x‖ ≤ ‖error α (operator q.e) (forcing q.e) (state q) x‖ := by
  let r := error α (operator q.e) (forcing q.e) (state q) x
  have h := (norm_fst_le r.2).trans (norm_snd_le r)
  rw [Prod.norm_def]
  exact max_le ((norm_fst_le r.2.1).trans h)
    ((norm_fst_le r.2.1.2).trans ((norm_snd_le r.2.1).trans h))

section Algebra
variable {w a b s : ℝ}

omit [NormedSpace ℝ E] in
theorem gain_add {u v : E} (hw : 0 ≤ w) (hu : w * ‖u‖ ≤ a*s) (hv : w * ‖v‖ ≤ b*s) :
    w * ‖u+v‖ ≤ (a+b)*s := by
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add hu hv

omit [NormedSpace ℝ E] in
theorem gain_sub {u v : E} (hw : 0 ≤ w) (hu : w * ‖u‖ ≤ a*s) (hv : w * ‖v‖ ≤ b*s) :
    w * ‖u-v‖ ≤ (a+b)*s := by
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw).trans ?_
  rw [mul_add,add_mul]
  exact add_le_add hu hv

theorem gain_fine {u : Rows} (hw : 0 ≤ w) (hu : w * ‖u‖ ≤ a) :
    w * ‖fine u‖ ≤ a := (mul_le_mul_of_nonneg_left (fine_norm _) hw).trans hu

theorem gain_apply {A : E →L[ℝ] F} {v : E} (hw : 0 ≤ w)
    (hu : w * ‖A‖ ≤ a*s) (hv : ‖v‖ ≤ b) : w * ‖A v‖ ≤ a*b*s := by
  refine (mul_le_mul_of_nonneg_left ((A.le_opNorm v).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) hw).trans ?_
  rw [← mul_assoc,mul_right_comm a]
  exact mul_le_mul_of_nonneg_right hu ((norm_nonneg _).trans hv)

end Algebra

namespace Data
variable (h : Data q N m U x) (c : Coefficients q N m P x)
include h c

theorem minor_bound (hn : 1 ≤ N) (ha : α.length = N) :
    m ^ (power α + 3/10) * ‖minor q α x‖ ≤ (P + P*U) * size q N m x := by
  have hw := (Real.rpow_pos_of_pos h.pos (power α + 3/10)).le
  have hg := weaken h.pos h.small (show power α ≤ power α + 3/10 by linarith)
    (norm_nonneg _) (h.geometry (α := α) (by omega) ha.le)
  have hf : ‖fderiv ℝ (forcing q.e) (state q x)‖ ≤ P := c.drhs.value
  have ht : ‖fderiv ℝ (operator q.e) (state q x)‖ ≤ P := c.dop.value
  rw [minor,linear_apply]
  refine gain_sub hw ?_ (gain_apply hw ?_ (h.gradient_bound hn))
  · refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul hf hg (mul_nonneg hw (norm_nonneg _)) c.pos
  · refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul ht hg (mul_nonneg hw (norm_nonneg _)) c.pos

theorem reduced_bound (hn : 1 ≤ N) (ha : α.length = N) (hp : 1 ≤ power α) :
    m ^ (power α + 3/10) * ‖fine (reduced q α x)‖ ≤ reducedCost N U P * size q N m x := by
  have hw := (Real.rpow_pos_of_pos h.pos (power α + 3/10)).le
  have hs := scale_nonneg q N m x
  have h₁ := nonlinear_bound h.pos h.small hs h.nonneg c.pos h.tame c.drhs ha.le hp
  have h₂ := nonlinear_bound h.pos h.small hs h.nonneg c.pos h.tame c.dop ha.le hp
  have h₃ := interior_bound h.pos h.small hs h.nonneg c.pos h.smooth.packed h.tame c.op ha.le hp
  rw [reduced,map_add,map_sub,map_sub,map_sub]
  exact gain_add hw (gain_fine hw (h.minor_bound c hn ha))
    (gain_sub hw (gain_sub hw (gain_sub hw (gain_fine hw (h.short_gain (norm_nonneg _) h₁))
      (gain_fine hw (gain_apply hw (h.short_gain (norm_nonneg _) h₂) (h.gradient_bound hn))))
        (h.retained_bound c hn ha hp)) (gain_fine hw (h.short_gain (norm_nonneg _) h₃)))

theorem shorter_bound (hn : 2 ≤ N) (ha : α.length = N) (hp : 1 ≤ power α) (hi : i ∈ α) :
    m ^ (power α + 3/10) * ‖lower q (α.erase i) x‖ ≤ rowCost N U P * size q N m x := by
  obtain ⟨he,ht⟩ := removed hi ha
  have hl : (α.erase i).length = α.length - 1 := by omega
  have hs := short hp
  rw [← hl] at hs
  refine h.short_gain (norm_nonneg _) ?_
  refine (mul_le_mul_of_nonneg_left (lower_le _ _ _) (Real.rpow_pos_of_pos h.pos _).le).trans ?_
  exact error_bound h.pos h.small (scale_nonneg _ _ _ _) h.nonneg c.pos h.smooth.packed h.tame
    c.op c.rhs ha.le (by omega) ht (by omega) hs

/-- This bound for the complete error applies at every positive order.
For the fine row it is used only one order below N. -/
theorem complete_bound (hn : 0 < α.length) (ha : α.length ≤ N) :
    m ^ (power α + 3/10) * ‖error α (operator q.e) (forcing q.e) (state q) x‖ ≤
      rowCost N U P * scale q N m x :=
  error_bound h.pos h.small (scale_nonneg _ _ _ _) h.nonneg c.pos h.smooth.packed h.tame
    c.op c.rhs ha le_rfl le_rfl hn (full α)

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
