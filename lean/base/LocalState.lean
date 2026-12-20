import Coupling
import TestedSquares

/-!
# Recovering the state for the local top order terms

The linear maps in the local terms use the product norm on (v,w,k/J).
The energy sums squares over the transverse indices. Passing from this
sum to the maximum norm costs no factor depending on the number of
indices. The inverse spacing stays entirely in the argument k/J.
-/

namespace Cusp.LocalState
open Column Equivalence LocalEnergy
noncomputable section

def cost (M H : ℝ) : ℝ := Real.sqrt (H * StripNorm.columnCost M)

theorem cost_nonneg (M H : ℝ) : 0 ≤ cost M H := Real.sqrt_nonneg _

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

theorem triple_sq (v : E) (w : ι → E) (r : ι → ℝ) :
    ‖(v,w,r)‖ ^ 2 ≤ ‖v‖ ^ 2 + Equivalence.sq w + Equivalence.sq r := by
  rw [add_assoc]
  exact (StripNorm.pair_sq (v,w,r)).trans (add_le_add le_rfl
    ((StripNorm.pair_sq (w,r)).trans (add_le_add (StripNorm.array_sq w) (StripNorm.array_sq r))))

variable [NormedSpace ℝ E] {c : Coeff ι E} {u : Data ι E} {S : Form E} {a M H : ℝ}

theorem metric (hS : ∀ v, Compare H (S v v) (‖v‖ ^ 2)) (z : E) (y : ι → E) :
    Compare H (Coupling.square S z y) (‖z‖ ^ 2 + Equivalence.sq y) :=
  (hS z).add_pair (Compare.sum (hS z).one fun i => hS (y i))

/-- The form and column comparisons each enter once before taking
the square root. Positivity of J suffices, with no lower cutoff. -/
theorem bound_sq (h : Bounds c a M) (hl : Lower c a) (ha : 0 < a)
    (hS : ∀ v, Compare H (S v v) (‖v‖ ^ 2)) (hj : 0 < c.J)
    (hv : c.ℓ u.v = 0) (hw : ∀ i, c.ℓ (u.w i) = 0) (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0) :
    ‖(u.v, u.w, ratio c u)‖ ^ 2 ≤
      H * StripNorm.columnCost M * Coupling.square S (c.Z u) (Corrected.B c u) := by
  have hc := (metric hS (c.Z u) (Corrected.B c u)).trans
    (equivtop (u := u) h ha hl hj hR hV hv hw)
  rw [← sq_ratio] at hc
  exact (triple_sq u.v u.w (ratio c u)).trans hc.reverse

theorem bound (h : Bounds c a M) (hl : Lower c a) (ha : 0 < a)
    (hS : ∀ v, Compare H (S v v) (‖v‖ ^ 2)) (hj : 0 < c.J)
    (hv : c.ℓ u.v = 0) (hw : ∀ i, c.ℓ (u.w i) = 0) (hR : c.ℓ c.R = 1) (hV : c.ℓ c.V = 0) :
    ‖(u.v, u.w, ratio c u)‖ ≤
      cost M H * Real.sqrt (Coupling.square S (c.Z u) (Corrected.B c u)) := by
  have hm := zero_le_one.trans (StripNorm.columnCost_one h.one)
  have hh := zero_le_one.trans (hS 0).one
  have ht := Real.sqrt_le_sqrt (bound_sq (u := u) h hl ha hS hj hv hw hR hV)
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (mul_nonneg hh hm)] at ht
  exact ht

end
end Cusp.LocalState
