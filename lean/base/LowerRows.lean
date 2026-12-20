import LowSpatial
import RawSquare
import LocalOperator

/-!
# The two rows multiplied by the spacing

In the transverse terms the derivatives of the coefficients of Z
cancel against the corresponding terms of Q₀ and the Y source.
We therefore use the next derivative of the field directly.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set Column
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def rowZ (c : Coeff ι E) (u : Data ι E) (du : ι → Data ι E) (r : Errors ι E)
    (δ : Dir ι → Change ι E) : E :=
  (∑ i, c.C i (c.ehat r i)) + c.T u (δ .t) + c.σ • c.T u (δ .a) -
    ∑ i, c.D i (c.Z (du i))

def rowY (c : Coeff ι E) (u : Data ι E) (du : ι → Data ι E) (r : Errors ι E)
    (δ : Dir ι → Change ι E) (i : ι) : E :=
  -c.P (c.Z (du i)) + c.ehat r i - u.k i • c.D₀ (fun n => (δ n).V)

def lowerJ (c : Coeff ι E) (A B : LocalEnergy.Form E) (h : ℝ)
    (u : Data ι E) (du : ι → Data ι E) (r : Errors ι E) (δ : Dir ι → Change ι E) : ℝ :=
  2 * A (c.Z u - h • c.M (c.Z u)) (rowZ c u du r δ) +
    (∑ i, B (c.Y u i) (c.Y u i)) + 2 * ∑ i, A (c.Y u i) (rowY c u du r δ i)

def lowerMQ (c : Coeff ι E) (A : LocalEnergy.Form E) (h : ℝ)
    (u : Data ι E) (r : Errors ι E) (δ : Dir ι → Change ι E) : ℝ :=
  2 * A (c.Z u - h • c.M (c.Z u)) (c.M (c.Q r u δ))

structure LowerBounds (c : Coeff ι E) (A B : LocalEnergy.Form E)
    (δ : Dir ι → Change ι E) (L : ℝ) : Prop extends LocalOperator.Bounds c δ L where
  one : 1 ≤ L
  proj : ‖c.P‖ ≤ L
  drift : ∀ i, |c.d i| ≤ L
  metric : ‖A‖ ≤ L
  material : ‖B‖ ≤ L

end
end Cusp.StripNorm
