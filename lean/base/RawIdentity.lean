import RawMeasure
import RawDiff
import RawTime
import RawSource
import RawGerm
import TopMatch

/-!
# The corrected source on the moving graph

There are two corrections. The derivative of the time coefficient gives
the positive multiple of the commuted V. The differential in the state
variables at fixed first derivatives is subtracted exactly once.
-/
namespace Cusp.StripNorm.Frozen
open Frame Normal Column Chain
open scoped ContDiff
noncomputable section

variable {κ ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Symbols ι E} {t a : κ} {y : ι → κ}

variable [Fintype κ] [DecidableEq κ] [FiniteDimensional ℝ E]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {q r : D → Q ι E} {x : D}
open scoped Topology
variable {φ : D → ℝ} {l : D →L[ℝ] ℝ} {U : D → E}
  {A : E → E →L[ℝ] E} {U₀ : E} {S : Q ι E → LocalEnergy.Form E}

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem pack_add (v u w : E) (g c : ι → E) (k j : ι → ℝ) (p : ℝ) :
    (v - (-p) • u - w, (fun i => g i - c i), (fun i => k i - j i)) =
      (v,g,k) + (p • u,0,0) - (w,c,j) := by
  simp only [neg_smul, sub_neg_eq_add]
  exact Prod.ext rfl (Prod.ext (by change g - c = g + 0 - c; rw [add_zero])
    (by change k - j = k + 0 - j; rw [add_zero]))

set_option maxHeartbeats 600000 in
theorem corrected_eq (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ∀ᶠ z in 𝓝 x, b.RegularAt (q z))
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (L : Output ι E →L[ℝ] ℝ)
    (ψ : D → ℝ) (α : List κ) (χ : ℝ) :
    L (pack (h.jet ψ α χ (rows e t a y b q r x α))) =
      Composition.corrected e t Prod.fst α (entry b t a y L) component
        (L ∘ forcing b) (πH ι E) q r x := by
  rw [Composition.corrected,
    source_eq_principal L h.graph h.ref (solution_germ h hs) (reference_germ h)
      (fun i => entry_smooth t a y L i h.regular) α,
    timeTerm_eq e t a y b L α h.graph h.ref hta hy x,
    limited_eq e t a y L h.graph h.regular r α, ← map_add, ← map_sub]
  apply congrArg L
  let g := rowError (b.coeff (q x)) (lineData e t a y q r α x)
  let u := column (mixed e α (q-r) x)
  let w := linear b t a y (site e q x) (mixed e α (q-r) x).2.2
  let δ := (lineVariation e t a y b q x .t).J
  change (g.v - (-(α.count t : ℝ) * δ) • u.v - w.1,
    (fun i => g.compat i - w.2.1 i), (fun i => g.k i - w.2.2 i)) = _
  rw [neg_mul]
  exact pack_add g.v u.v w.1 g.compat w.2.1 g.k w.2.2 ((α.count t : ℝ) * δ)

end
end Cusp.StripNorm.Frozen
