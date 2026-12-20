import LabelReference
import RawSource

/-!
# Commuting the scalar spacing equation

Freeze the graph value and expand the whole principal row in the state
and geometry coordinates. The product rule is applied only after the
two local equations have been identified, so the resulting source is
the actual spacing component of the commuted row.
-/
namespace Cusp.StripNorm.Frozen
open Filter Frame Chain Composition Column Normal
open scoped ContDiff Topology
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def labelPart (c : Coeff ι E) (t a : κ) (y : ι → κ) (ξ : κ → Q ι E) : ℝ :=
  (rowError c (fun d => column (ξ (direction t a y d)))).j

theorem label_add (c : Coeff ι E) (t a : κ) (y : ι → κ) (ξ ζ : κ → Q ι E) :
    labelPart c t a y (ξ + ζ) = labelPart c t a y ξ + labelPart c t a y ζ := by
  simp only [labelPart, rowError, Coeff.along, Coeff.D₀, Pi.add_apply, scalar_add]
  simp only [column, Prod.fst_add, Prod.snd_add, Finset.sum_add_distrib, smul_add, mul_add]
  abel

theorem label_smul (c : Coeff ι E) (t a : κ) (y : ι → κ) (r : ℝ) (ξ : κ → Q ι E) :
    labelPart c t a y (r • ξ) = r • labelPart c t a y ξ := by
  simp only [labelPart, rowError, Coeff.along, Coeff.D₀, Pi.smul_apply, scalar_smul]
  simp only [column, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_left_comm c.J r,
    mul_left_comm c.σ r, mul_left_comm (c.d _) r, ← Finset.mul_sum, mul_add, mul_sub]

def labelLinear (c : Coeff ι E) (t a : κ) (y : ι → κ) : (κ → Q ι E) →ₗ[ℝ] ℝ where
  toFun := labelPart c t a y
  map_add' := label_add c t a y
  map_smul' r ξ := label_smul c t a y r ξ

variable [Fintype κ] [DecidableEq ι] [FiniteDimensional ℝ E]

def labelOperator (b : Symbols ι E) (t a : κ) (y : ι → κ) (z : Q ι E) :
    (κ → Q ι E) →L[ℝ] ℝ :=
  (labelLinear (b.coeff z) t a y).toContinuousLinearMap

theorem labelOperator_apply (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (z : Q ι E) (ξ : κ → Q ι E) :
    labelOperator b t a y z ξ = labelPrincipal b t a y (z,ξ) := rfl

theorem labelOperator_drop (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (z : Q ι E) (ξ : κ → Q ι E) :
    labelOperator b t a y z (fun k => (0, (ξ k).2.1, (ξ k).2.2)) =
      labelOperator b t a y z ξ := rfl

variable [DecidableEq κ] {b : Symbols ι E}

def labelEntry (b : Symbols ι E) (t a : κ) (y : ι → κ) (i : Index κ ι E) (z : Q ι E) : ℝ :=
  labelOperator b t a y z (basisSlot i)

theorem labelExpand (b : Symbols ι E) (t a : κ) (y : ι → κ) (z : Q ι E) (ξ : κ → Q ι E) :
    labelPrincipal b t a y (z,ξ) =
      ∑ i : Index κ ι E, labelEntry b t a y i z * component i (ξ i.1) := by
  let v := fun k => ((0 : E),(ξ k).2.1,(ξ k).2.2)
  rw [← labelOperator_apply, ← labelOperator_drop b t a y z ξ]
  change labelOperator b t a y z v = _
  rw [← Finset.univ_sum_single v, map_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun k _ => expand_slot (labelOperator b t a y z) k (ξ k)

theorem labelEntry_smooth (t a : κ) (y : ι → κ) (i : Index κ ι E)
    {z : Q ι E} (hb : b.RegularAt z) : ContDiffAt ℝ ∞ (labelEntry b t a y i) z := by
  have hp : ContDiffAt ℝ ∞ (fun u : Q ι E => (u,basisSlot i)) z :=
    contDiffAt_id.prodMk contDiffAt_const
  have h := labelPrincipal_smooth (w := (z,basisSlot i)) hb t a y
  exact h.comp (f := fun u : Q ι E => (u,basisSlot i)) z hp

variable [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {x : D}

theorem label_principal_row (e : κ → D) (b : Symbols ι E) (t a : κ) (y : ι → κ)
    (q : D → Q ι E) {w : D → Q ι E} (hw : ContDiff ℝ ∞ w) (x : D) :
    Difference.row e Prod.fst (entries (labelEntry b t a y) q) (components component w) x =
      labelPrincipal b t a y (q x, fun i => directional e i w x) := by
  rw [Difference.row, Finset.sum_apply, labelExpand]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (labelEntry b t a y i (q x) * ·) (mixed_projection e [i.1] hw (component i) x)

theorem label_equation_row (hq : ContDiff ℝ ∞ q)
    (h : ∀ᶠ z in 𝓝 x, labelForcing b (q z) = labelPrincipal b t a y (site e q z)) :
    Difference.row e Prod.fst (entries (labelEntry b t a y) q) (components component q) =ᶠ[𝓝 x]
      labelForcing b ∘ q := by
  filter_upwards [h] with z hz
  rw [label_principal_row e b t a y q hq z]
  exact hz.symm

theorem label_source_eq_principal (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (h : ∀ᶠ z in 𝓝 x, labelForcing b (q z) = labelPrincipal b t a y (site e q z))
    (h₀ : ∀ᶠ z in 𝓝 x, labelForcing b (r z) = labelPrincipal b t a y (site e r z))
    (hs : b.RegularAt (q x)) (α : List κ) :
    Composition.source e Prod.fst α (labelEntry b t a y) component (labelForcing b) q r x =
      labelPrincipal b t a y (q x, fun i => directional e i (mixed e α (q-r)) x) := by
  have hd : ContDiff ℝ ∞ (q-r) := hq.sub hr
  have ha (i : Index κ ι E) : ContDiffAt ℝ ∞ (entries (labelEntry b t a y) q i) x :=
    (labelEntry_smooth t a y i hs).comp x hq.contDiffAt
  have hu (i : Index κ ι E) : ContDiff ℝ ∞ (components component q i) :=
    (component i).contDiff.comp hq
  have hv (i : Index κ ι E) : ContDiff ℝ ∞ (components component r i) :=
    (component i).contDiff.comp hr
  rw [Composition.source, commuted_at e Prod.fst α ha hu hv
    (label_equation_row hq h) (label_equation_row hr h₀), column_project e α component hq hr]
  exact label_principal_row e b t a y q (Composition.smooth e α hd) x

variable {φ ψ : D → ℝ} {l : D →L[ℝ] ℝ} {U : D → E}
  {A : E → E →L[ℝ] E} {U₀ : E} {S : Q ι E → LocalEnergy.Form E}

theorem label_eq (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (hs : ∀ᶠ z in 𝓝 x, b.RegularAt (q z)) (hr : ∀ᶠ z in 𝓝 x, b.RegularAt (r z))
    (hψ : LabelReference e t a b r ψ x) (α : List κ) :
    (rowError (b.coeff (q x)) (lineData e t a y q r α x)).j =
      Composition.source e Prod.fst α (labelEntry b t a y) component (labelForcing b) q r x :=
  (label_source_eq_principal h.graph h.ref (label_solution_germ h hs)
    (label_reference_germ h hr hψ) h.regular α).symm

end
end Cusp.StripNorm.Frozen
