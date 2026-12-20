import PhysicalPoints
import MetricLift
import CoefficientLines

/-!
# The two coordinate lines for the normal multiplier

All spatial derivatives of the multiplier and all coefficients of its
time and label fluxes are evaluated on the graph. We need smoothness
of the matrix fields, not of a choice of the parameter naming them.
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
open Column
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {ν : ℝ} {p : LowTest.Point f}

def axisPoint (e : κ → D) (t a : κ) (x : D) (s u : ℝ) : D :=
  x + s • e t + u • e a

theorem axis_time (s : ℝ) : axisPoint e t a x s 0 = FromGraph.line x (e t) s := by
  simp only [axisPoint,FromGraph.line,zero_smul,add_zero]

theorem axis_label (u : ℝ) : axisPoint e t a x 0 u = FromGraph.line x (e a) u := by
  simp only [axisPoint,FromGraph.line,zero_smul,add_zero]

def metricPath (e : κ → D) (t a : κ) (q : D → Q ι E) (x : D) (g : MetricLift b S f (q x))
    (s u : ℝ) := g.pick (q (axisPoint e t a x s u))

theorem AtPoint.line_metric (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (g : MetricLift b S f (q x)) (i : κ) :
    ∀ᶠ s in 𝓝 (0 : ℝ), let w := q (FromGraph.line x (e i) s)
      f.A (g.pick w) = S w ∧ f.M (g.pick w) = (b.coeff w).M := by
  have ht := (FromGraph.along e i ((contDiff_infty_iff_fderiv.mp h.graph).1 x)).continuousAt
  have hc : Filter.Tendsto (q ∘ FromGraph.line x (e i)) (𝓝 0) (𝓝 (q x)) := by
    simpa only [Function.comp_apply, FromGraph.line_zero] using ht.tendsto
  exact (hc.eventually g.realizes).mono fun _ he => ⟨he.1,he.2.1⟩

theorem derivative_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {p : ℝ → V} (h : DifferentiableAt ℝ p 0) : HasDerivAt p (deriv p 0) 0 :=
  h.hasDerivAt

set_option maxHeartbeats 230000 in
def AtPoint.multiplierJet (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (g : MetricLift b S f (q x)) (hη : DifferentiableAt ℝ η x) (ν : ℝ) : LowTest.Jet f := by
  let k := metricPath e t a q x g
  have ht := h.metric_lines t (fun s => k s 0) (by
    have he : (fun s => k s 0) = fun s => g.pick (q (FromGraph.line x (e t) s)) :=
      funext fun s => congrArg (g.pick ∘ q) (axis_time (e := e) (t := t) (a := a) (x := x) s)
    rw [he]
    exact h.line_metric g t)
  have ha := h.metric_lines a (k 0) (by
    have he : k 0 = fun s => g.pick (q (FromGraph.line x (e a) s)) :=
      funext fun s => congrArg (g.pick ∘ q) (axis_label (e := e) (t := t) (a := a) (x := x) s)
    rw [he]
    exact h.line_metric g a)
  let c := fun z => b.coeff (q z)
  have hj : DifferentiableAt ℝ (fun z => (c z).J) x :=
    h.evolution.toCompatible.graph_at.snd.fst.fst
  have At := derivative_zero (p := fun s => f.A (k s 0)) ht.1
  have Aa := derivative_zero (p := fun s => f.A (k 0 s)) ha.1
  have Bt := derivative_zero (p := fun s => LowTest.B f (k s 0)) ht.2.1
  have Ba := derivative_zero (p := fun s => LowTest.B f (k 0 s)) ha.2.1
  have Qa := derivative_zero (p := fun s => LowTest.Q f (k 0 s)) ha.2.2
  refine {
    t := 0, a := 0, κ := k
    J := fun s u => (c (axisPoint e t a x s u)).J
    σ := fun s u => (c (axisPoint e t a x s u)).σ
    «ω» := fun u => η (FromGraph.line x (e a) u) / ν
    Jt := directional e t (fun z => (c z).J) x
    Ja := directional e a (fun z => (c z).J) x
    σa := directional e a (fun z => (c z).σ) x
    ω' := directional e a η x / ν
    At := _, Aa := _, Bt := _, Ba := _, Qa := _
    dJt := ?_, dJa := ?_, dσa := ?_
    dω := (FromGraph.along e a hη).div_const ν
    dAt := At, dAa := Aa, dBt := Bt, dBa := Ba, dQa := Qa }
  · simp only [axis_time]
    exact FromGraph.along e t hj
  · simp only [axis_label]
    exact FromGraph.along e a hj
  · simp only [axis_label]
    exact FromGraph.along e a h.evolution.toCompatible.sigma_at

set_option maxHeartbeats 500000 in
theorem AtPoint.multiplier_link (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (g : MetricLift b S f (q x)) (hη : DifferentiableAt ℝ η x) (ν : ℝ)
    (hν : 0 < ν) (hfix : ∀ᶠ s in 𝓝 (0 : ℝ), η (FromGraph.line x (e t) s) = η x)
    (hj : p.j = h.multiplierJet g hη ν)
    (hd : p.dy = TransportFlux.dy ((lines e t a y b q r [] x))) : LowLink e t a y b q r S η x ν p := by
  have mt (s : ℝ) : metricPath e t a q x g s 0 = g.pick (q (FromGraph.line x (e t) s)) :=
    congrArg (g.pick ∘ q) (axis_time (e := e) (t := t) (a := a) (x := x) s)
  have ma (s : ℝ) : metricPath e t a q x g 0 s = g.pick (q (FromGraph.line x (e a) s)) :=
    congrArg (g.pick ∘ q) (axis_label (e := e) (t := t) (a := a) (x := x) s)
  refine ⟨?_,?_,?_,hd⟩
  · filter_upwards [h.line_metric g t,hfix] with s hs he
    rw [hj]
    simp only [AtPoint.multiplierJet,add_zero,axis_time,FromGraph.line_zero,mt]
    exact ⟨trivial,hs.1,hs.2,(mul_div_cancel₀ (η x) hν.ne').trans he.symm⟩
  · filter_upwards [h.line_metric g a] with u hu
    rw [hj]
    simp only [AtPoint.multiplierJet,add_zero,axis_label,ma]
    exact ⟨trivial,trivial,hu.1,hu.2,mul_div_cancel₀ _ hν.ne'⟩
  · rw [hj]
    change f.R (metricPath e t a q x g 0 0) = _
    have hm : metricPath e t a q x g 0 0 = g.pick (q x) :=
      (ma 0).trans (congrArg (g.pick ∘ q) (FromGraph.line_zero x (e a)))
    rw [hm]
    exact g.realizes.self_of_nhds.2.2

end
end Cusp.StripNorm
