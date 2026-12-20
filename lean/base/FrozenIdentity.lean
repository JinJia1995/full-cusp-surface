import FrozenCompat
import FrozenSmooth

/-!
# Identification at a solution of the graph equations

The residual vanishes at a solution. In its derivative with respect to
the graph value, separate the state increment from the increment of the
physical value, spacing and slopes. The first summand is exactly the
local triple used in the energy estimate, with coefficient one.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
namespace Frozen

theorem at_solution (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    residual b t a y (site e q x) = 0 :=
  Prod.ext (v_zero h) (compat_zero h)

theorem source_eq (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    forcing b (q x) = principal b t a y (site e q x) :=
  sub_eq_zero.mp (at_solution h)

variable [Fintype κ]

theorem split_value (b : Normal.Symbols ι E) (t a : κ) (y : ι → κ)
    (w : Site κ ι E) (z : Q ι E) :
    fderiv ℝ (residual b t a y) w (z,0) =
      linear b t a y w z.2.2 + fderiv ℝ (residual b t a y) w ((z.1,z.2.1,0),0) := by
  rw [linear_apply, ← map_add]
  simp only [Prod.mk_add_mk, zero_add, add_zero]

theorem coefficient (e : κ → D) (t a : κ) (y : ι → κ)
    (b : Normal.Symbols ι E) (q r : D → Q ι E) (x : D) (α : List κ) :
    let w := site e q x
    let z := mixed e α (q-r) x
    let L := rows e t a y b q r x α
    fderiv ℝ (residual b t a y) w (z,0) =
      (L.v,L.compat,L.k) + fderiv ℝ (residual b t a y) w ((z.1,z.2.1,0),0) :=
  split_value b t a y _ _

end Frozen
end
end Cusp.StripNorm
