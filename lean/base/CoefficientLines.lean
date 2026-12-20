import LowMatch

/-!
# Differentiating the three forms in the low order multiplier

The parameter space of the family is only topological. Agreement on
a coordinate line transfers differentiability of the graph coefficients
to the two factors of the products AM and AM².
-/
namespace Cusp.StripNorm
open Frame
open scoped Topology

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}

theorem AtPoint.metric_lines (h : AtPoint e t a y b q r φ l U A U₀ S x)
    {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E} (i : κ) (k : ℝ → T)
    (hg : ∀ᶠ s in 𝓝 (0 : ℝ), let v := FromGraph.line x (e i) s
      f.A (k s) = S (q v) ∧ f.M (k s) = (b.coeff (q v)).M) :
    DifferentiableAt ℝ (fun s => f.A (k s)) 0 ∧
    DifferentiableAt ℝ (fun s => LowTest.B f (k s)) 0 ∧
    DifferentiableAt ℝ (fun s => LowTest.Q f (k s)) 0 := by
  have ha : DifferentiableAt ℝ (fun s => f.A (k s)) 0 :=
    ((along_graph (A := S) (x := x) e i h.graph h.metric).congr_of_eventuallyEq
      (hg.mono fun _ hs => hs.1)).differentiableAt
  have hm : DifferentiableAt ℝ (fun s => f.M (k s)) 0 :=
    ((along_graph (A := fun z => (b.coeff z).M) (x := x) e i h.graph
      (h.regular.smooth.M.differentiableAt (by simp))).congr_of_eventuallyEq
      (hg.mono fun _ hs => hs.2)).differentiableAt
  have hb : DifferentiableAt ℝ (fun s => LowTest.B f (k s)) 0 := ha.clm_comp hm
  exact ⟨ha, hb, hb.clm_comp hm⟩

end Cusp.StripNorm
