import Compatible

/-!
# The longitudinal equation from the two formulas for D(F)

Here D is the time derivative plus σ times the label derivative.
The inputs DJ, DK, DF and Ga stand for D(J), D(K), D(F) and ∂ₐG.
The argument below is algebraic. The only link between the transverse
matrices and their moving frame counterparts is Cᵢ = Dᵢ + dᵢ I.
-/

namespace Cusp.FromGraph

open Column Normal
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The two expressions for D(F) with F = R + JV, the product rule
for ∂ₐG, the equations for spacing and slopes, and the compatibility
equation for W. Only ∂ₐKᵢ has already been replaced by ∂ᵢJ. -/
structure VBalance (c : Coeff ι E) (q : Model ι E) (x : Jet ι E)
    (DJ : ℝ) (DK : ι → ℝ) (DF Ga : E) : Prop where
  first : DF = -Ga - x.σa • (c.R + c.J • c.V)
  second : DF = -q.RU (c.M c.V + ∑ i, c.D i (q.W i)) +
    slope c DK + DJ • c.V + c.J • (x.t.1 + c.σ • x.a.1)
  label_G : Ga =
    (q.MU (c.R + c.J • c.V) - ∑ i, (x.g i).1 • c.C i) c.V + c.M x.a.1 +
    ∑ i, (q.DU i (c.R + c.J • c.V) (q.W i) + c.D i (x.a.2 i))
  spacing : DJ = q.L (c.R + c.J • c.V) + (∑ i, c.d i * (x.g i).1) - c.J * x.σa
  slopes : ∀ i, DK i = q.L (q.W i) + (∑ j, c.d j * (x.g j).2 i) - c.J * x.σy i
  compat : ∀ i, x.a.2 i = c.J • (x.y i).1 + slope c (x.g i).2 +
    (x.g i).1 • c.V + q.RU (q.W i)

namespace VBalance

variable {c : Coeff ι E} {q : Model ι E} {x : Jet ι E}
  {DJ : ℝ} {DK : ι → ℝ} {DF Ga : E} (h : VBalance c q x DJ DK DF Ga)

include h

/-- Interchange the two finite sums so that dᵢ and Dᵢ act on exactly
the same slope variation in the final equation. -/
theorem slope_drift :
    slope c DK = (∑ i, q.L (q.W i) • c.Ri i) +
      (∑ i, c.d i • slope c (x.g i).2) - c.J • (∑ i, x.σy i • c.Ri i) := by
  simp only [Normal.slope, h.slopes, sub_smul, add_smul, Finset.sum_smul, mul_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.smul_sum]
  rw [Finset.sum_comm (f := fun i j => c.d j • (x.g j).2 i • c.Ri i)]

/-- Express the two terms in D(J)V in the order in which they cancel
against ∂ₐG and the JV part of Fσₐ. -/
theorem spacing_drift :
    DJ • c.V = q.L (c.R + c.J • c.V) • c.V +
      (∑ i, (x.g i).1 • c.d i • c.V) - x.σa • c.J • c.V := by
  rw [h.spacing, sub_smul, add_smul, Finset.sum_smul, mul_smul, smul_comm c.J x.σa]
  have he (i : ι) : (c.d i * (x.g i).1) • c.V = (x.g i).1 • c.d i • c.V := by
    rw [mul_comm, mul_smul]
  simp only [he]

/-- In the derivative of G the Cᵢ and Dᵢ contributions containing ∂ᵢJ
leave only the scalar shift. This is the term also present in D(J)V. -/
theorem expand_G :
    Ga = q.MU (c.R + c.J • c.V) c.V - (∑ i, (x.g i).1 • c.d i • c.V) +
      c.M x.a.1 + (∑ i, q.DU i (c.R + c.J • c.V) (q.W i)) +
      c.J • (∑ i, c.D i (x.y i).1) + (∑ i, c.D i (slope c (x.g i).2)) +
      ∑ i, c.D i (q.RU (q.W i)) := by
  rw [h.label_G]
  simp only [h.compat, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, Coeff.C_apply, map_add, map_smul, smul_add,
    Finset.sum_add_distrib, Finset.smul_sum]
  abel

/-- The unprojected V equation with its full source. This derivation
does not use a positive spacing, division by J or the projected inverse. -/
theorem row : VRow c q x := by
  have he := h.second.symm.trans h.first
  rw [h.slope_drift, h.spacing_drift, h.expand_G,
    add_comm _ (c.J • (x.t.1 + c.σ • x.a.1))] at he
  unfold VRow sourceV
  rw [eq_sub_of_add_eq he]
  simp only [Coeff.C_apply, Finset.sum_add_distrib, smul_add]
  abel

end VBalance

end
end Cusp.FromGraph
