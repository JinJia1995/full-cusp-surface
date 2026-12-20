import Normal

/-!
# The normal inverse on the fixed state space

The polarization and the oblique projection vary with the graph point.
To take derivatives of the inverse, we first extend the shifted normal
map by the identity on the polarization line. The resulting operator acts
on the original state space. Its inverse after projection agrees with
the solution operator used in Section 8.
-/

namespace Cusp.Normal
open Cusp.Column

noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shifted normal matrix on the projected component and the
identity on the complementary component. -/
def lift (c : Coeff ι E) : E →L[ℝ] E :=
  ((c.P.comp c.M).comp c.P + (c.J * c.σ) • c.P) + (ContinuousLinearMap.id ℝ E - c.P)

/-- The definition uses only the coefficients. No choice of a lower
bound or of a basis of the label hyperplane occurs in it. -/
def extended (c : Coeff ι E) : E →L[ℝ] E := (lift c).inverse.comp c.P

theorem lift_apply (c : Coeff ι E) (v : E) :
    lift c v = c.P (c.M (c.P v)) + (c.J * c.σ) • c.P v + (v - c.P v) := rfl

variable {c : Coeff ι E}

theorem lift_ker (v : E) (hv : c.ℓ v = 0) :
    lift c v = c.P (c.M v) + (c.J * c.σ) • v := by
  rw [lift_apply, c.P_fixed v hv, sub_self, add_zero]

theorem lift_polarization (hR : c.ℓ c.R = 1) : lift c c.R = c.R := by
  have hp : c.P c.R = 0 := Inverse.project_polarization (ℓ := c.ℓ.toLinearMap) hR
  rw [lift_apply, hp, map_zero, map_zero, smul_zero, sub_zero, add_zero, zero_add]

/-- The only contribution seen by the label comes from the complement. -/
theorem label_lift (hR : c.ℓ c.R = 1) (v : E) : c.ℓ (lift c v) = c.ℓ v := by
  rw [lift_apply, map_add, map_add, map_sub, map_smul, c.P_range hR,
    c.P_range hR, smul_zero, add_zero, zero_add, sub_zero]

variable [FiniteDimensional ℝ E]

namespace Gap

variable (h : Gap c)
include h

/-- A null vector first has zero label. The inverse on the hyperplane
then shows that it vanishes. -/
theorem lift_bijective : Function.Bijective (lift c) := by
  have hi : Function.Injective (lift c).toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    change lift c v = 0 at hv
    have hk : c.ℓ v = 0 := by rw [← label_lift h.unit, hv, map_zero]
    rw [lift_ker v hk] at hv
    exact (h.solve_left v hk).symm.trans (by rw [hv, map_zero])
  exact ⟨hi, LinearMap.surjective_of_injective hi⟩

theorem lift_invertible : (lift c).IsInvertible := by
  let e := LinearEquiv.ofBijective (lift c).toLinearMap h.lift_bijective
  exact ⟨e.toContinuousLinearEquiv, rfl⟩

theorem solve_label (b : E) : c.ℓ (h.solve b) = 0 :=
  (h.iso.symm (h.project b)).property

theorem lift_solve (b : E) : lift c (h.solve b) = c.P b := by
  rw [lift_ker _ (h.solve_label b)]
  exact congrArg Subtype.val (h.iso.apply_symm_apply (h.project b))

/-- The extension returns exactly the same vector for every input,
including those which do not have zero label. -/
theorem extended_eq : (extended c).toLinearMap = h.solve := by
  apply LinearMap.ext
  intro b
  change (lift c).inverse (c.P b) = h.solve b
  exact h.lift_invertible.inverse_apply_eq.mpr (h.lift_solve b).symm

theorem extended_apply (b : E) : extended c b = h.solve b :=
  LinearMap.congr_fun h.extended_eq b

theorem extended_bound : ‖extended c‖ ≤ (2 / h.δ) * ‖c.P‖ := by
  have hδ : 0 ≤ 2 / h.δ := div_nonneg zero_le_two h.positive.le
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hδ (norm_nonneg _))
  intro b
  rw [h.extended_apply, mul_assoc]
  exact (h.solve_bound b).trans (mul_le_mul_of_nonneg_left (c.P.le_opNorm b) hδ)

theorem extended_solve (b : E) :
    c.ℓ (extended c b) = 0 ∧ c.P (c.M (extended c b)) +
      (c.J * c.σ) • extended c b = c.P b := by
  rw [h.extended_apply]
  exact ⟨h.solve_label b, (lift_ker _ (h.solve_label b)).symm.trans (h.lift_solve b)⟩

end Gap

/-- At zero spacing simplicity and symmetry alone supply the gap,
since the perturbation of the projected matrix is zero. -/
theorem lift_at_zero {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (hn : Inverse.Normal c.ℓ.toLinearMap c.R c.M.toLinearMap B) (hJ : c.J = 0) :
    (lift c).IsInvertible ∧ ∀ b : E,
      c.ℓ (extended c b) = 0 ∧ c.P (c.M (extended c b)) = c.P b := by
  obtain ⟨δ,hδ,hl⟩ := hn.lower
  have hsmall : |c.J * c.σ| ≤ δ / 2 := by
    rw [hJ, zero_mul, abs_zero]
    exact (half_pos hδ).le
  let h : Gap c := ⟨hn.normalized, δ, hδ, hl, hsmall⟩
  refine ⟨h.lift_invertible, fun b => ?_⟩
  simpa only [hJ, zero_mul, zero_smul, add_zero] using h.extended_solve b

end

end Cusp.Normal
