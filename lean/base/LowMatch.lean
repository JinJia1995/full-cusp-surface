import ChartParts
import GraphFrames
import LowCurves

/-!
# Matching the multiplier with the graph below top order

Only the coefficients on the time line and the speed at its center
are needed to identify the energy rate. The multiplier jet carries
the label derivatives used in the flux. The signed remainder contains
their contribution through the derivative of the normal flux.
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

/-- The scalar weight on a label is constant along the time line. -/
structure LowLink (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ)
    (x : D) (ν : ℝ) (p : LowTest.Point f) : Prop where
  time : ∀ᶠ s in 𝓝 (0 : ℝ), let v := FromGraph.line x (e t) s
    p.j.J (s+p.j.t) p.j.a = (b.coeff (q v)).J ∧
    f.A (p.j.κ (s+p.j.t) p.j.a) = S (q v) ∧
    f.M (p.j.κ (s+p.j.t) p.j.a) = (b.coeff (q v)).M ∧ ν * p.j.ω p.j.a = η v
  label : ∀ᶠ s in 𝓝 (0 : ℝ), let v := FromGraph.line x (e a) s
    p.j.J p.j.t (s+p.j.a) = (b.coeff (q v)).J ∧
    p.j.σ p.j.t (s+p.j.a) = (b.coeff (q v)).σ ∧
    f.A (p.j.κ p.j.t (s+p.j.a)) = S (q v) ∧
    f.M (p.j.κ p.j.t (s+p.j.a)) = (b.coeff (q v)).M ∧ ν * p.j.ω (s+p.j.a) = η v
  polarization : f.R p.j.k = (b.coeff (q x)).R
  drift : p.dy = TransportFlux.dy (lines e t a y b q r [] x)

theorem LowLink.speed (g : LowLink e t a y b q r S η x ν p) :
    p.j.σ p.j.t p.j.a = (b.coeff (q x)).σ := by
  simpa only [zero_add, FromGraph.line_zero] using g.label.self_of_nhds.2.1

theorem LowLink.center (g : LowLink e t a y b q r S η x ν p) :
    p.j.J p.j.t p.j.a = (b.coeff (q x)).J ∧ f.A p.j.k = S (q x) ∧
    f.M p.j.k = (b.coeff (q x)).M ∧ ν * p.j.ω p.j.a = η x := by
  simpa only [zero_add, FromGraph.line_zero, LowTest.Jet.k] using g.time.self_of_nhds

omit [Fintype ι] [DecidableEq ι] in
theorem low_test_vector (j : LowTest.Jet f) (ν s : ℝ) (z : E) :
    j.test ν s j.a z z =
      f.A (j.κ s j.a) z (z - (ν * j.ω j.a) • f.M (j.κ s j.a) z) :=
  (j.test_left ν s j.a z z).trans (f.symm _ _ _)

set_option maxHeartbeats 500000 in
theorem LowLink.line (g : LowLink e t a y b q r S η x ν p)
    (h : AtPoint e t a y b q r φ l U A U₀ S x) (ψ : D → ℝ) (α : List κ) (ha : α.length < N) :
    ∀ᶠ s in 𝓝 (0 : ℝ), chartSquare N e q r φ ψ b S η α (FromGraph.line x (e t) s) =
      baseSquare e q r φ ψ b S α (FromGraph.line x (e t) s) +
      p.j.lowFlux ν (b.coeff (q x)) (column (mixed e α (q - r) x))
      (lines e t a y b q r α x) (lineSymm e t a y S q x) .t s := by
  have hb := column_realizes e t a y α h.regular h.graph h.ref
  filter_upwards [g.time] with s hs
  obtain ⟨hJ,hA,hM,hη⟩ := hs
  rw [p.j.lowFlux_time ν _ _ _ _ hb, low_test_vector, hJ, hA, hM, hη]
  simp only [chartSquare, testedDensity, testedPair, testVector, transverseColumns,
    if_neg ha.ne, mul_add]
  rfl

def lowColumns (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (S : Q ι E → LocalEnergy.Form E)
    (x : D) (ν : ℝ) (p : LowTest.Point f) : LowTest.Columns f (List κ) where
  p := p
  Z α := (b.coeff (q x)).Z (column (mixed e α (q - r) x))
  Y α := Real.sqrt (TransportFlux.square (b.coeff (q x)) (column (mixed e α (q - r) x)) (S (q x)))
  other α :=
    let F := p.j.lowFlux ν (b.coeff (q x)) (column (mixed e α (q - r) x))
      (lines e t a y b q r α x) (lineSymm e t a y S q x)
    p.χ^2 * ((p.j.lowSources ν (b.coeff (q x)) (column (mixed e α (q - r) x))
      (rowError (b.coeff (q x)) (lineData e t a y q r α x)) (lineChange e t a y b q x)
      (lines e t a y b q r α x) (lineSymm e t a y S q x)) -
        (deriv (F .a) 0 + ∑ i, deriv (F (.y i)) 0)) +
      p.χ^2 * deriv (baseSquare e q r φ ψ b S α ∘ FromGraph.line x (e t)) 0

omit [DecidableEq ι] in
theorem low_rate_split {D σ P Y G L χ : ℝ} {F : Dir ι → ℝ → ℝ}
    (hr : D = χ^2 * deriv (F .t) 0 + χ^2 * G)
    (hd : ColumnFlux.divergence F = P + σ * Y + L) :
    D = χ^2 * (P + σ * Y) +
      (χ^2 * (L - (deriv (F .a) 0 + ∑ i, deriv (F (.y i)) 0)) + χ^2 * G) := by
  unfold ColumnFlux.divergence at hd
  rw [add_assoc, ← eq_sub_iff_add_eq] at hd
  rw [hr, hd]
  ring


theorem low_Y_sq (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (S : Q ι E → LocalEnergy.Form E)
    (x : D) (ν : ℝ) (p : LowTest.Point f)
    (hp : ∀ v, 0 ≤ S (q x) v v) (α : List κ) :
    (lowColumns e t a y b q r φ ψ S x ν p).Y α ^ 2 =
      TransportFlux.square (b.coeff (q x)) (column (mixed e α (q - r) x)) (S (q x)) :=
  Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => hp _))

set_option maxHeartbeats 850000 in
theorem ChartPatch.low (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
    (ht : τ ∈ Icc t₀ t₁) (z : Ω) (h : AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (g : LowLink e t a y b q r S η (X τ z) ν p) (hc : χ z = p.χ) (α : List κ) (ha : α.length < N) :
    let v := lowColumns e t a y b q r φ ψ S (X τ z) ν p
    (w.word N α).rate τ z = p.raw ν (v.Z α) (v.Y α) + v.other α := by
  obtain ⟨hJ,hA,hM,_⟩ := g.center
  have hb := column_realizes e t a y α h.regular h.graph h.ref
  have hs : TransportFlux.Frame (b.coeff (q (X τ z))) (lines e t a y b q r α (X τ z))
      (f.A p.j.k) (lineSymm e t a y S q (X τ z)) := by
    rw [hA]
    exact h.transport_frame α
  obtain ⟨hd,hf⟩ := p.j.lowCurves ν (h.raw α) h.chart.kernel.self_of_nhds h.polar
    _ _ _ _ hb hJ g.speed hM (h.chart.fixed h.graph h.positive.ne').self_of_nhds
    (h.label_derivative α) hs
  have hr := (w.parts N α ht z (hd .t) (g.line h ψ α ha)).2
  have hdy : p.dy = TransportFlux.dy (lines e t a y b q r α (X τ z)) := g.drift
  rw [hc] at hr
  rw [hA, ← hdy] at hf
  dsimp only
  rw [LowTest.Point.raw, low_Y_sq e t a y b q r φ ψ S (X τ z) ν p h.nonneg]
  exact low_rate_split hr hf

end
end Cusp.StripNorm
