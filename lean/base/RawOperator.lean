import FrozenSmooth

/-!
# The principal operator at a fixed graph value

The scalar s contains both a derivative of K and projected derivatives of
V and W. Its linearity gives the same property for the three principal rows.
The time coefficient can then be read off by testing a single direction.
-/

namespace Cusp.StripNorm.Frozen
open Frame Normal Column
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem scalar_add (c : Coeff ι E) (v w : Q ι E) :
    c.s (column (v + w)) = c.s (column v) + c.s (column w) := by
  simp only [Coeff.s, column, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    map_add, Finset.sum_add_distrib]
  abel

theorem scalar_smul (c : Coeff ι E) (r : ℝ) (w : Q ι E) :
    c.s (column (r • w)) = r * c.s (column w) := by
  simp only [Coeff.s, column, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
    ← Finset.smul_sum, ← smul_add, smul_eq_mul, mul_left_comm (c.ℓ _) r,
    ← Finset.mul_sum, mul_sub]

/-- Evaluate the V, compatibility and K rows for a fixed coefficient record. -/
def rawPart (c : Coeff ι E) (t a : κ) (y : ι → κ) (ξ : κ → Q ι E) : Output ι E :=
  let g := rowError c (fun d => column (ξ (StripNorm.direction t a y d)))
  (g.v, g.compat, g.k)

theorem raw_add (c : Coeff ι E) (t a : κ) (y : ι → κ) (ξ ζ : κ → Q ι E) :
    rawPart c t a y (ξ + ζ) = rawPart c t a y ξ + rawPart c t a y ζ := by
  apply Prod.ext
  · simp only [rawPart, rowError, Coeff.along, Pi.add_apply, scalar_add]
    simp only [column, Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add,
      Finset.sum_add_distrib, add_smul, smul_add]
    abel
  · apply Prod.ext
    · funext i
      simp only [rawPart, rowError, column, Prod.fst_add, Prod.snd_add,
        Pi.add_apply, Finset.sum_add_distrib, add_smul, smul_add]
      abel
    · funext i
      simp only [rawPart, rowError, Coeff.along, Coeff.D₀, Pi.add_apply, scalar_add]
      simp only [column, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        Finset.sum_add_distrib, smul_add, mul_add]
      abel

theorem raw_smul (c : Coeff ι E) (t a : κ) (y : ι → κ) (r : ℝ) (ξ : κ → Q ι E) :
    rawPart c t a y (r • ξ) = r • rawPart c t a y ξ := by
  apply Prod.ext
  · simp only [rawPart, rowError, Coeff.along, Pi.smul_apply, scalar_smul]
    simp only [column, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul,
      smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_comm c.J r, smul_comm c.σ r,
      smul_add, smul_sub]
  · apply Prod.ext
    · funext i
      simp only [rawPart, rowError, column, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_comm c.J r, smul_sub]
    · funext i
      simp only [rawPart, rowError, Coeff.along, Coeff.D₀, Pi.smul_apply, scalar_smul]
      simp only [column, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
        mul_left_comm c.J r, mul_left_comm c.σ r, mul_left_comm (c.d _) r,
        ← Finset.mul_sum, mul_add, mul_sub]

def rawLinear (c : Coeff ι E) (t a : κ) (y : ι → κ) : (κ → Q ι E) →ₗ[ℝ] Output ι E where
  toFun := rawPart c t a y
  map_add' := raw_add c t a y
  map_smul' r ξ := raw_smul c t a y r ξ

theorem raw_time [DecidableEq κ] (c : Coeff ι E) (t a : κ) (y : ι → κ)
    (ha : a ≠ t) (hy : ∀ i, y i ≠ t) (w : Q ι E) :
    rawPart c t a y (Pi.single t w) = (c.J • w.2.2.1, 0, w.2.1.2) := by
  simp [rawPart, rowError, Coeff.s, Coeff.along, Coeff.D₀, column,
    StripNorm.direction, Pi.single_apply, ha, hy]
  rfl

variable [DecidableEq ι] [Fintype κ] [FiniteDimensional ℝ E]

/-- Freeze the graph value z and retain all derivative directions as inputs. -/
def op (b : Symbols ι E) (t a : κ) (y : ι → κ) (z : Q ι E) :
    (κ → Q ι E) →L[ℝ] Output ι E :=
  (rawLinear (b.coeff z) t a y).toContinuousLinearMap

theorem op_apply (b : Symbols ι E) (t a : κ) (y : ι → κ) (z : Q ι E) (ξ : κ → Q ι E) :
    op b t a y z ξ = principal b t a y (z, ξ) := rfl

theorem op_drop (b : Symbols ι E) (t a : κ) (y : ι → κ) (z : Q ι E) (ξ : κ → Q ι E) :
    op b t a y z (fun i => (0, (ξ i).2.1, (ξ i).2.2)) = op b t a y z ξ := rfl

theorem op_time [DecidableEq κ] (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (ha : a ≠ t) (hy : ∀ i, y i ≠ t) (z w : Q ι E) :
    op b t a y z (Pi.single t w) = ((b.coeff z).J • w.2.2.1, 0, w.2.1.2) :=
  raw_time (b.coeff z) t a y ha hy w

end
end Cusp.StripNorm.Frozen
