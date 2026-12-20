import CartesianCusp

/-!
# Linearization of a normalized eigenpair

Pair the linearized eigenvector equation with the reference eigenvector.
Self-adjointness eliminates the vector variation and positivity eliminates
the speed variation. Simplicity then leaves only a multiple of the
reference vector, which the normalization fixes.
-/

namespace Cusp.Branch

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem constrained_injective (B : LocalEnergy.Form E) (A : E →L[ℝ] E) (r : E)
    (μ : ℝ) (ℓ : E →L[ℝ] ℝ) (pos : ∀ v, v ≠ 0 → 0 < B v v)
    (adj : ∀ v w, B (A v) w = B v (A w)) (eig : A r = μ • r)
    (simple : ∀ v, A v = μ • v → ∃ a : ℝ, v = a • r) (unit : ℓ r = 1)
    (v : E × ℝ) (null : (A v.1 - μ • v.1 - v.2 • r, ℓ v.1) = 0) :
    v = 0 := by
  have row : A v.1 - μ • v.1 - v.2 • r = 0 := congrArg Prod.fst null
  have label : ℓ v.1 = 0 := congrArg Prod.snd null
  have hr : r ≠ 0 := by
    intro h
    rw [h, map_zero] at unit
    exact zero_ne_one unit
  have paired : B (A v.1 - μ • v.1) r = 0 := by
    rw [map_sub, ContinuousLinearMap.sub_apply, adj, eig, map_smul, map_smul,
      ContinuousLinearMap.smul_apply, sub_self]
  rw [sub_eq_zero.mp row, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    mul_eq_zero_iff_right (pos r hr).ne'] at paired
  rw [paired, zero_smul, sub_zero, sub_eq_zero] at row
  obtain ⟨a, ha⟩ := simple v.1 row
  rw [ha, map_smul, unit, smul_eq_mul, mul_one] at label
  exact Prod.ext (ha.trans (by rw [label, zero_smul, Prod.fst_zero])) paired

/-- Normalize the inner product functional at a nonzero reference vector. -/
theorem functional {r : E} (hr : r ≠ 0) : ∃ ℓ : E →L[ℝ] ℝ, ℓ r = 1 := by
  let L := innerSL ℝ r
  have pos : 0 < L r := real_inner_self_pos.mpr hr
  exact ⟨(L r)⁻¹ • L, inv_mul_cancel₀ pos.ne'⟩

end Cusp.Branch
