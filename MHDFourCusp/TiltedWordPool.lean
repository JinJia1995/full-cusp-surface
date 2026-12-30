import MHDFourCusp.RecoveryProductShift

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

variable {q : Chart} {N : ℕ} {m : ℝ} {x : Point} {α : Word} {i : Index}

/-- These two pointwise bounds do not use the native spatial spacing
slope or a low-order supremum. The number m may therefore be the
minimum on another positive cut through x. -/
theorem singleton_pools_on_cut (hs : Smooth q x) (hm : 0 < m)
    (hmin : m ≤ q.J x) (hJ : q.J x ≤ 1)
    (ha : α.length = N) (hi : i ∈ α) :
    m ^ (power α + 3/10) * ‖basePart q α i x‖ ≤ size q N m x ∧
    m ^ (power α + 3/10) *
      (Real.sqrt (q.J x) * ‖statePart q α i x‖) ≤ size q N m x := by
  have hc (β : Word) : 0 ≤ m ^ (2 * power β) * Hierarchy.raw q N β x :=
    mul_nonneg (Real.rpow_pos_of_pos hm _).le (Hierarchy.raw_pos hs N β)
  have hden : 0 ≤ density q N m x := Finset.sum_nonneg fun β _ => hc β
  have col {β : Word} (hβ : 0 < β.length) (hN : β.length ≤ N) :
      m ^ (2 * power β) * Hierarchy.raw q N β x ≤ density q N m x :=
    Finset.single_le_sum (f := fun β => m ^ (2 * power β) * Hierarchy.raw q N β x)
      (fun β _ => hc β) (positive_mem hβ hN)
  have geom {β : Word} (hβ : 0 < β.length) (hN : β.length ≤ N) :
      m ^ power β * ‖geometric q β x‖ ≤ size q N m x := by
    apply (Real.le_sqrt (mul_nonneg (Real.rpow_pos_of_pos hm _).le (norm_nonneg _))
      hden).mpr
    rw [mul_pow,sq_weight hm.le]
    refine (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hm _).le).trans (col hβ hN)
    have hg := StripNorm.geometry_sq (jet β (state q) x) (jet β q.Φ x)
    rw [Frame.complement] at hg
    exact hg.trans (StripNorm.base_le _ _ hs.valid.positive.le)
  have stateBound {β : Word} (hβ : 0 < β.length) (hN : β.length ≤ N) :
      m ^ power β * (Real.sqrt (q.J x) * ‖jet β (state q) x‖) ≤ size q N m x := by
    apply (Real.le_sqrt (mul_nonneg (Real.rpow_pos_of_pos hm _).le
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hden).mpr
    rw [mul_pow,sq_weight hm.le,mul_pow,Real.sq_sqrt hs.valid.positive.le]
    exact (mul_le_mul_of_nonneg_left (Hierarchy.raw_controls hs hJ N β)
      (Real.rpow_pos_of_pos hm _).le).trans (col hβ hN)
  have hsmall : m ≤ 1 := hmin.trans hJ
  have hw := (Real.rpow_pos_of_pos hm (power α + 3/10)).le
  constructor
  · apply weighted_pi _ hw
    intro j
    rcases base_or_zero hs α i j with hz | he
    · rw [hz,norm_zero,mul_zero]
      exact Real.sqrt_nonneg _
    rw [he]
    exact weaken hm hsmall (shift_le hi j) (norm_nonneg _)
      (geom (by simp) (removed hi ha).1.le)
  · rw [← mul_assoc]
    apply weighted_pi _ (mul_nonneg hw (Real.sqrt_nonneg _))
    intro j
    rcases state_or_zero hs α i j with hz | ⟨_,he⟩
    · rw [hz,norm_zero,mul_zero]
      exact Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_left he (mul_nonneg hw (Real.sqrt_nonneg _))).trans ?_
    rw [mul_assoc]
    exact weaken hm hsmall (shift_le hi j) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
      (stateBound (by simp) (removed hi ha).1.le)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.singleton_pools_on_cut
