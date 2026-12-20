import MatrixRange
import ReferenceCompact
import MultiplierError

/-!
# The matrix bounds on a temporary interval

The compact coefficient range and the reference derivatives fix the
bound. The strength, width and profile of the multiplier may then vary.
Only the two explicit bounds for its value and label derivative are used.
-/

namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Set
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E} {K : Set (Q ι E)}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}
  {M H L L' ν δ : ℝ}

set_option maxHeartbeats 1400000 in
theorem MatrixFirst.jet {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
    (m : MatrixFirst e b S q x L) (h : AtPoint e t a y b q r φ l U A U₀ S x)
    (g : MetricLift b S f (q x)) (hη : DifferentiableAt ℝ η x)
    (hH : ∀ v, ‖v‖ ^ 2 ≤ H * S (q x) v v)
    {p : LowTest.Point f} (hj : p.j = h.multiplierJet g hη ν)
    (hv : |η x / ν| ≤ 2 * δ) (hd : |directional e a η x / ν| ≤ 1)
    (hL : L ≤ L') : p.ErrorBounds L' H δ := by
  let k := metricPath e t a q x g
  have mt (s : ℝ) : k s 0 = g.pick (q (FromGraph.line x (e t) s)) :=
    congrArg (g.pick ∘ q) (axis_time (e := e) (t := t) (a := a) (x := x) s)
  have ma (s : ℝ) : k 0 s = g.pick (q (FromGraph.line x (e a) s)) :=
    congrArg (g.pick ∘ q) (axis_label (e := e) (t := t) (a := a) (x := x) s)
  have ht := m.on_line (f := f) t (fun s => k s 0) (by
    filter_upwards [h.line_metric g t] with s hs
    rw [mt]
    exact hs)
  have ha := m.on_line (f := f) a (k 0) (by
    filter_upwards [h.line_metric g a] with s hs
    rw [ma]
    exact hs)
  have hk : p.j.k = g.pick (q x) := by
    rw [hj]
    exact (ma 0).trans (congrArg (g.pick ∘ q) (FromGraph.line_zero x (e a)))
  have hA : f.A p.j.k = S (q x) := by rw [hk]; exact g.realizes.self_of_nhds.1
  have hM : f.M p.j.k = (b.coeff (q x)).M := by rw [hk]; exact g.realizes.self_of_nhds.2.1
  constructor
  · rw [hj]
    change 0 ≤ (b.coeff (q (axisPoint e t a x 0 0))).J
    rw [axis_label,FromGraph.line_zero]
    exact h.positive.le
  · rw [hj]
    exact (m.dJ t).trans hL
  · rw [hj]
    exact (m.dJ a).trans hL
  · rw [hj]
    change |(b.coeff (q (axisPoint e t a x 0 0))).σ| ≤ L'
    rw [axis_label,FromGraph.line_zero]
    exact m.speed.trans hL
  · rw [hj]
    exact (m.dσ a).trans hL
  · rw [hA]
    exact m.metric.trans hL
  · rw [LowTest.B,hA,hM]
    exact m.normal.trans hL
  · rw [hj]
    exact ht.1.trans hL
  · rw [hj]
    exact ha.1.trans hL
  · rw [hj]
    exact ht.2.1.trans hL
  · rw [hj]
    exact ha.2.1.trans hL
  · rw [hj]
    exact ha.2.2.trans hL
  · rw [hj]
    change |η (FromGraph.line x (e a) 0) / ν| ≤ 2 * δ
    rw [FromGraph.line_zero]
    exact hv
  · rw [hj]
    exact hd
  · intro v
    rw [Coercive.Family.sq,hA]
    exact hH v

namespace Window
variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [MeasurableSpace Ω] {m : Measure Ω} [Fintype κ] [DecidableEq κ]
  {X : ℝ → Ω → D} {χ : Ω → ℝ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ}
  {d N : ℕ} {B : Finset (List κ)} {C t₀ t₁ : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S (fun _ => 0) χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem matrix_window (hk : IsCompact K) (radius : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc t₀ t₁, envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius →
      ∀ {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E} {center : Set Ω}
        {η : D → ℝ} {ν δ L' : ℝ}
        (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
        (g : MultiplierSetup f center e t a q b S η χ (X τ) ν) (z : Ω),
        |η (X τ z) / ν| ≤ 2 * δ → |directional e a η (X τ z) / ν| ≤ 1 → L ≤ L' →
        ((g.data h).points e t a y b q r (X τ) z).ErrorBounds L' H δ := by
  obtain ⟨B₀,hr⟩ := w.reference_order 1
  obtain ⟨L,hL,hu⟩ := matrix_range e hk w.test.regular w.metric (radius + B₀)
  refine ⟨L,hL,?_⟩
  intro τ ht hz T inst f center η ν δ L' h g z hv hd hL'
  have hx := w.here τ ht z
  have he := hu q w.graph _ hx (w.first_size hz (fun z i => hr [i] (by simp) τ ht z) z)
  exact he.jet (h z) (g.lift z) (g.regular z) (fun v => (w.test.form _ hx v).reverse)
    rfl hv hd hL'

end Window
end
end Cusp.StripNorm
