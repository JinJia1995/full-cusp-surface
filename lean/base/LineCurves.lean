import ColumnBridge
import Geometric
import ColumnFlux

/-!
# Column curves from a smooth graph

For each direction the same straight line carries the graph coefficients,
the commuted difference, and the symmetrizer. Its tangent fixes the order of
differentiation. The coefficient variations are derivatives of the actual
graph, while the column data are derivatives of the graph difference.
-/

namespace Cusp.StripNorm

open Frame Chain Column
open scoped ContDiff
noncomputable section

variable {κ ι D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def direction (t a : κ) (y : ι → κ) : Dir ι → κ
  | .t => t
  | .a => a
  | .y i => y i

def lineSymm (e : κ → D) (t a : κ) (y : ι → κ)
    (S : Q ι E → LocalEnergy.Form E) (q : D → Q ι E) (x : D) (ν : Dir ι) (s : ℝ) :=
  S (q (FromGraph.line x (e (direction t a y ν)) s))

variable [Fintype ι] {q r : D → Q ι E} {x : D} {S : Q ι E → LocalEnergy.Form E}

/-- Apply the derivative in direction ν after all the derivatives in α. -/
def lineData (e : κ → D) (t a : κ) (y : ι → κ) (q r : D → Q ι E)
    (α : List κ) (x : D) (ν : Dir ι) : Data ι E :=
  column (directional e (direction t a y ν) (mixed e α (q - r)) x)

theorem along_graph {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : κ → D) (i : κ) {A : Q ι E → F} (hq : ContDiff ℝ ∞ q)
    (hA : DifferentiableAt ℝ A (q x)) :
    HasDerivAt (fun s => A (q (FromGraph.line x (e i) s)))
      (directional e i (A ∘ q) x) 0 :=
  FromGraph.along e i (hA.comp x ((contDiff_infty_iff_fderiv.mp hq).1 x))

theorem lineSymm_diff (e : κ → D) (t a : κ) (y : ι → κ) (hq : ContDiff ℝ ∞ q)
    (hS : DifferentiableAt ℝ S (q x)) (ν : Dir ι) :
    DifferentiableAt ℝ (lineSymm e t a y S q x ν) 0 :=
  (along_graph (F := LocalEnergy.Form E) (x := x) (A := S)
    e (direction t a y ν) hq hS).differentiableAt

variable [DecidableEq ι] {b : Normal.Symbols ι E}

def lines (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (α : List κ) (x : D) (ν : Dir ι) : Curve ι E where
  coeff s := b.coeff (q (FromGraph.line x (e (direction t a y ν)) s))
  data s := column (mixed e α (q - r) (FromGraph.line x (e (direction t a y ν)) s))

def lineChange (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q : D → Q ι E) (x : D) (ν : Dir ι) : Change ι E where
  M := directional e (direction t a y ν) (fun z => (b.coeff (q z)).M) x
  C i := directional e (direction t a y ν) (fun z => (b.coeff (q z)).C i) x
  V := directional e (direction t a y ν) (fun z => (b.coeff (q z)).V) x

def lineVariation (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q : D → Q ι E) (x : D) (ν : Dir ι) : Geometric.Variation ι E where
  J := directional e (direction t a y ν) (fun z => (b.coeff (q z)).J) x
  R := directional e (direction t a y ν) (fun z => (b.coeff (q z)).R) x
  Ri i := directional e (direction t a y ν) (fun z => (b.coeff (q z)).Ri i) x
  V := directional e (direction t a y ν) (fun z => (b.coeff (q z)).V) x

theorem lines_coeff (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (α : List κ) (x : D) (ν : Dir ι) :
    (lines e t a y b q r α x ν).coeff 0 = b.coeff (q x) := by
  simp only [lines, FromGraph.line_zero]

theorem lines_data (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (α : List κ) (x : D) (ν : Dir ι) :
    (lines e t a y b q r α x ν).data 0 = column (mixed e α (q - r) x) := by
  simp only [lines, FromGraph.line_zero]

/-- All four components use the derivative of the same commuted field.
The formula includes α = []. -/
theorem geometric_realizes (e : κ → D) (t a : κ) (y : ι → κ) (α : List κ)
    (hb : b.RegularAt (q x)) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (ν : Dir ι) :
    Geometric.Realizes (lines e t a y b q r α x ν) (b.coeff (q x))
      (column (mixed e α (q - r) x)) (lineData e t a y q r α x ν)
      (lineVariation e t a y b q x ν) := by
  let i := direction t a y ν
  have hs := hb.smooth
  have hd := FromGraph.along e i
    ((contDiff_infty_iff_fderiv.mp (Composition.smooth e α (hq.sub hr))).1 x)
  have hg := (G ι E).hasFDerivAt.comp_hasDerivAt 0 hd
  have hh := (H ι E).hasFDerivAt.comp_hasDerivAt 0 hd
  refine ⟨lines_coeff _ _ _ _ _ _ _ _ _ _, lines_data _ _ _ _ _ _ _ _ _ _,
    along_graph e i hq (hs.J.differentiableAt (by simp)),
    along_graph e i hq (hs.R.differentiableAt (by simp)),
    fun j => along_graph e i hq ((hs.Ri j).differentiableAt (by simp)),
    along_graph e i hq (hs.V.differentiableAt (by simp)), ?_, ?_, ?_, ?_⟩
  · exact (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).hasFDerivAt.comp_hasDerivAt 0 hg
  · intro j
    let pr : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj j
    exact (pr.comp (ContinuousLinearMap.snd ℝ ℝ (ι → ℝ))).hasFDerivAt.comp_hasDerivAt 0 hg
  · exact (ContinuousLinearMap.fst ℝ E (ι → E)).hasFDerivAt.comp_hasDerivAt 0 hh
  · intro j
    let pr : (ι → E) →L[ℝ] E := ContinuousLinearMap.proj j
    exact (pr.comp (ContinuousLinearMap.snd ℝ E (ι → E))).hasFDerivAt.comp_hasDerivAt 0 hh

theorem column_realizes (e : κ → D) (t a : κ) (y : ι → κ) (α : List κ)
    (hb : b.RegularAt (q x)) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (ν : Dir ι) :
    (lines e t a y b q r α x ν).Realizes (b.coeff (q x)) (column (mixed e α (q - r) x))
      (lineData e t a y q r α x ν) (lineChange e t a y b q x ν) := by
  have hg := geometric_realizes e t a y α hb hq hr ν
  have hs := hb.smooth
  exact ⟨hg.coeff, hg.data, along_graph e (direction t a y ν) hq (hs.M.differentiableAt (by simp)),
    fun j => along_graph e (direction t a y ν) hq ((hs.transverse j).differentiableAt (by simp)),
    hg.dV, hg.dv, hg.dw, hg.dk⟩

theorem lines_diffM (e : κ → D) (t a : κ) (y : ι → κ) (r : D → Q ι E) (α : List κ)
    (hb : b.RegularAt (q x)) (hq : ContDiff ℝ ∞ q) (ν : Dir ι) :
    DifferentiableAt ℝ (fun s => ((lines e t a y b q r α x ν).coeff s).M) 0 :=
  (along_graph e (direction t a y ν) hq (hb.smooth.M.differentiableAt (by simp))).differentiableAt

theorem lines_diffσ (e : κ → D) (t a : κ) (y : ι → κ) (r : D → Q ι E) (α : List κ)
    (hb : b.RegularAt (q x)) (hq : ContDiff ℝ ∞ q) (ν : Dir ι) :
    DifferentiableAt ℝ (fun s => ((lines e t a y b q r α x ν).coeff s).σ) 0 :=
  (along_graph e (direction t a y ν) hq (hb.smooth.σ.differentiableAt (by simp))).differentiableAt

theorem lines_diffD (e : κ → D) (t a : κ) (y : ι → κ) (r : D → Q ι E) (α : List κ)
    (hb : b.RegularAt (q x)) (hq : ContDiff ℝ ∞ q) (ν : Dir ι) (i : ι) :
    DifferentiableAt ℝ (fun s => ((lines e t a y b q r α x ν).coeff s).D i) 0 :=
  (along_graph e (direction t a y ν) hq
    ((hb.smooth.D i).differentiableAt (by simp))).differentiableAt

theorem principal_diff (ν : Dir ι) {p : Q ι E} (hb : b.RegularAt p) :
    DifferentiableAt ℝ (fun w => ColumnFlux.principal (b.coeff w) ν) p := by
  have hs := hb.smooth
  have hj := hs.J.differentiableAt (by simp)
  cases ν with
  | t => exact hj.smul_const (ContinuousLinearMap.id ℝ E)
  | a =>
    exact ((hj.mul (hs.σ.differentiableAt (by simp))).smul_const
      (ContinuousLinearMap.id ℝ E)).add (hs.M.differentiableAt (by simp))
  | y i => exact hj.smul ((hs.D i).differentiableAt (by simp))

/-- The derivative of the flux matrix includes the derivative of S
as well as the derivative of the principal coefficient. -/
theorem lines_frame (e : κ → D) (t a : κ) (y : ι → κ) (r : D → Q ι E) (α : List κ)
    (hb : b.RegularAt (q x)) (hq : ContDiff ℝ ∞ q) (hS : DifferentiableAt ℝ S (q x))
    (hsym : ∀ v w, S (q x) v w = S (q x) w v)
    (hM : ∀ v w, S (q x) v ((b.coeff (q x)).M w) = S (q x) w ((b.coeff (q x)).M v))
    (hD : ∀ i v w, S (q x) v ((b.coeff (q x)).D i w) = S (q x) w ((b.coeff (q x)).D i v)) :
    ColumnFlux.Frame (b.coeff (q x)) (lines e t a y b q r α x)
      (S (q x)) (lineSymm e t a y S q x) := by
  refine ⟨fun ν => by simp only [lineSymm, FromGraph.line_zero], hsym, hM, hD, ?_⟩
  intro ν
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ :=
    (ContinuousLinearMap.compL ℝ E E ℝ).flip
  let P := fun z => ColumnFlux.principal (b.coeff z) ν
  have hl := ContinuousLinearMap.differentiableAt (𝕜 := ℝ) (E := E →L[ℝ] E)
    (F := (E →L[ℝ] ℝ) →L[ℝ] E →L[ℝ] ℝ) (x := P (q x)) L
  have hp : DifferentiableAt ℝ (fun z => L (P z)) (q x) :=
    hl.comp (q x) (principal_diff ν hb)
  have h : DifferentiableAt ℝ (fun z => ColumnFlux.matrix (b.coeff z) (S z) ν) (q x) :=
    DifferentiableAt.clm_comp (c := fun z => L (P z)) (d := S) hp hS
  exact (along_graph (F := LocalEnergy.Form E) (x := x)
    (A := fun z => ColumnFlux.matrix (b.coeff z) (S z) ν)
    e (direction t a y ν) hq h).differentiableAt

end
end Cusp.StripNorm
