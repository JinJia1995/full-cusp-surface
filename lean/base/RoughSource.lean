import RawSource
import RoughOperator
import RoughGerm
import RoughMeasure

/-!
# The rough source on the moving graph

For W and K the rough estimate retains the entire commutator. The
first slot is zero. Projecting these rows before differentiation and
then applying the local product rule gives the same result as projecting
the two actual rows of the jet. No correction for a time hit is made.
-/
namespace Cusp.StripNorm.Frozen

open Filter Frame Chain Composition
open scoped ContDiff Topology

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {e : κ → D} {t a : κ} {y : ι → κ}
  {q r : D → Q ι E} {x : D}

theorem rough_principal_row (e : κ → D) (b : Normal.Symbols ι E) (t a : κ) (y : ι → κ)
    (L : Output ι E →L[ℝ] ℝ) (q : D → Q ι E) {w : D → Q ι E}
    (hw : ContDiff ℝ ∞ w) (x : D) :
    Difference.row e Prod.fst (entries (roughEntry b t a y L) q) (components component w) x =
      L (roughPrincipal b t a y (q x, fun i => directional e i w x)) := by
  rw [Difference.row, Finset.sum_apply, roughExpand]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (roughEntry b t a y L i (q x) * ·) (mixed_projection e [i.1] hw (component i) x)

theorem rough_equation_row (L : Output ι E →L[ℝ] ℝ) (hq : ContDiff ℝ ∞ q)
    (h : ∀ᶠ z in 𝓝 x, roughForcing b (q z) = roughPrincipal b t a y (site e q z)) :
    Difference.row e Prod.fst (entries (roughEntry b t a y L) q) (components component q) =ᶠ[𝓝 x]
      (L ∘ roughForcing b) ∘ q := by
  filter_upwards [h] with z hz
  rw [rough_principal_row e b t a y L q hq z]
  exact congrArg L hz.symm

/-- First subtract the plane row, then commute the whole word. -/
theorem rough_source_eq_principal (L : Output ι E →L[ℝ] ℝ)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (h : ∀ᶠ z in 𝓝 x, roughForcing b (q z) = roughPrincipal b t a y (site e q z))
    (h₀ : ∀ᶠ z in 𝓝 x, roughForcing b (r z) = roughPrincipal b t a y (site e r z))
    (hs : b.RegularAt (q x)) (α : List κ) :
    Composition.source e Prod.fst α (roughEntry b t a y L) component (L ∘ roughForcing b) q r x =
      L (roughPrincipal b t a y (q x, fun i => directional e i (mixed e α (q-r)) x)) := by
  have hd : ContDiff ℝ ∞ (q-r) := hq.sub hr
  have ha (i : Index κ ι E) : ContDiffAt ℝ ∞ (entries (roughEntry b t a y L) q i) x :=
    (roughEntry_smooth t a y L i hs).comp x hq.contDiffAt
  have hu (i : Index κ ι E) : ContDiff ℝ ∞ (components component q i) :=
    (component i).contDiff.comp hq
  have hv (i : Index κ ι E) : ContDiff ℝ ∞ (components component r i) :=
    (component i).contDiff.comp hr
  rw [Composition.source, commuted_at e Prod.fst α ha hu hv
    (rough_equation_row L hq h) (rough_equation_row L hr h₀), column_project e α component hq hr]
  exact rough_principal_row e b t a y L q (Composition.smooth e α hd) x

variable {φ : D → ℝ} {l : D →L[ℝ] ℝ} {U : D → E}
  {A : E → E →L[ℝ] E} {U₀ : E} {S : Q ι E → LocalEnergy.Form E}

/-- The W and K rows of the same jet that is tested in the energy. -/
theorem rough_eq (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ∀ᶠ z in 𝓝 x, b.RegularAt (q z)) (L : Output ι E →L[ℝ] ℝ)
    (ψ : D → ℝ) (α : List κ) (χ : ℝ) :
    L (roughPack (h.jet ψ α χ (rows e t a y b q r x α))) =
      Composition.source e Prod.fst α (roughEntry b t a y L) component
        (L ∘ roughForcing b) q r x :=
  (rough_source_eq_principal L h.graph h.ref (rough_solution_germ h hs)
    (rough_reference_germ h) h.regular α).symm

end Cusp.StripNorm.Frozen
