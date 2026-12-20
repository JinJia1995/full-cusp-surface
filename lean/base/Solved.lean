import SmoothRows

/-!
# Solving the normal equation on the invertible set

The quantitative gap gives bounds on the compact state set. To write the
equation on an open neighborhood we only need invertibility of the lift
and the normalization of the polarization.
-/
namespace Cusp.Normal
open Cusp.Column
noncomputable section

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Coeff ι E} {q : Model ι E} {x : Jet ι E}

theorem extended_left (hR : c.ℓ c.R = 1) (hi : (lift c).IsInvertible)
    (v : E) (hv : c.ℓ v = 0) :
    (extended c).toLinearMap (c.P (c.M v) + (c.J * c.σ) • v) = v := by
  change (lift c).inverse (c.P (c.P (c.M v) + (c.J * c.σ) • v)) = v
  apply hi.inverse_apply_eq.mpr
  rw [map_add, map_smul, c.P_fixed _ (c.P_range hR _), c.P_fixed _ hv, lift_ker v hv]

variable [Fintype ι]

/-- Only the first component requires inversion. The second follows
from the compatibility of the label and transverse derivatives. -/
theorem solved_state (hR : c.ℓ c.R = 1) (hi : (lift c).IsInvertible) (hr : Raw c q x)
    (b : ι → Curve ι E) (hb : ∀ i, Trace (b i) c q x i) :
    x.a = c.J • stateMap c (extended c).toLinearMap (x.t, x.y) +
      geometryMap c (extended c).toLinearMap x.g + source c q (extended c).toLinearMap := by
  have hp := recover hR hr
  simp only [fun i => (hb i).split, add_smul, Finset.sum_add_distrib, smul_add] at hp
  have he : c.P (c.M x.a.1) + (c.J * c.σ) • x.a.1 =
      c.J • statePart c (x.t, x.y) + geometryPart c x.g + sourcePart c q := by
    rw [hp]
    simp only [statePart, geometryPart, sourcePart, smul_add, smul_sub, smul_neg]
    abel
  apply Prod.ext
  · have hv := extended_left hR hi _ hr.label
    rw [he, map_add, map_add, map_smul] at hv
    exact hv.symm
  · funext i
    change x.a.2 i = c.J • (x.y i).1 +
      (slope c (x.g i).2 + (x.g i).1 • c.V) + q.RU (q.W i)
    rw [hr.compat, add_assoc (c.J • _)]

variable [FiniteDimensional ℝ E] [DecidableEq ι]

theorem solved (hR : c.ℓ c.R = 1) (hi : (lift c).IsInvertible) (hr : Raw c q x)
    (b : ι → Curve ι E) (hb : ∀ i, Trace (b i) c q x i) :
    x.a = c.J • (timeOp c x.t + ∑ i, spaceOp c i (x.y i)) +
      (∑ i, geomOp c i (x.g i)) + source c q (extended c).toLinearMap := by
  have he : stateMap c (extended c).toLinearMap (x.t, x.y) =
      timeOp c x.t + ∑ i, spaceOp c i (x.y i) := by
    unfold spaceOp
    rw [← decompose]
    change stateMap c (extended c).toLinearMap (x.t, x.y) =
      stateMap c (extended c).toLinearMap (x.t, 0) + stateMap c (extended c).toLinearMap (0, x.y)
    rw [← map_add]
    simp
  unfold geomOp
  rw [solved_state hR hi hr b hb, he, decompose (geometryMap c (extended c).toLinearMap)]

end
end Cusp.Normal
