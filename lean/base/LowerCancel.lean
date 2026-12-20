import LowerRows
import LowSpatialLine

/-!
# Cancellation of transverse coefficient derivatives

The derivative of Z along a transverse line splits into Z applied to
the next field derivative and the coefficient variation T. The latter
cancels once in the tested Z equation and once in the projected Y
equation. We separate the pairing with MQ before estimating the terms
carrying a factor J.
-/

namespace Cusp.StripNorm
open Frame Chain Column LocalEnergy

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}

section Curves

variable {c : Coeff ι E} {u : Data ι E} {v : Dir ι → Data ι E}
  {δ : Dir ι → Change ι E} {path : Dir ι → Curve ι E}
  (hb : ∀ n, (path n).Realizes c u (v n) (δ n))
include hb

theorem rowZ_restore (r : Errors ι E) :
    rowZ c u (fun i => v (.y i)) r δ =
      c.Q₀ r u δ - ∑ i, c.D i (deriv (path (.y i)).Z 0) := by
  simp only [rowZ, Coeff.Q₀, fun n => (hb n).derivZ.deriv, Coeff.dZ_restore,
    map_add, Finset.sum_add_distrib]
  abel

theorem rowY_restore (r : Errors ι E) (i : ι) :
    TransportFlux.source c u r δ path i = rowY c u (fun j => v (.y j)) r δ i := by
  simp only [TransportFlux.source, rowY, (hb (.y i)).derivZ.deriv, Coeff.dZ_restore,
    map_add, fun n => (hb n).dV.deriv]
  abel

theorem lower_sources_cancel (j : LowTest.Jet f) (ν : ℝ) (r : Errors ι E)
    (metric : Dir ι → ℝ → Form E) {A : Form E} {h : ℝ}
    (hA : f.A j.k = A) (hM : f.M j.k = c.M) (hh : ν * j.ω j.a = h) :
    j.lowSources ν c u r δ path metric =
      lowerMQ c A h u r δ + c.J *
        lowerJ c A (c.D₀ (fun n => deriv (metric n) 0)) h u (fun i => v (.y i)) r δ := by
  have ht (w : E) : j.test ν j.t j.a (c.Z u) w = A (c.Z u - h • c.M (c.Z u)) w := by
    rw [j.test_left, hh]
    exact congrArg₂ (fun (a : Form E) (m : E →L[ℝ] E) => a (c.Z u - h • m (c.Z u)) w) hA hM
  simp only [LowTest.Jet.lowSources, TransportFlux.error, TransportFlux.paired,
    lowerMQ, lowerJ, rowZ_restore hb r, rowY_restore hb r, ht, hA, map_sub, map_sum]
  ring

end Curves

variable {κ D : Type*} [DecidableEq ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D}
  {ν : ℝ} {p : LowTest.Point f}

theorem LowLink.lower_cancel (g : LowLink e t a y b q r S η x ν p)
    (h : AtPoint e t a y b q r φ l U A U₀ S x) (α : List κ) :
    let c := b.coeff (q x)
    let u := column (mixed e α (q-r) x)
    let v := lineData e t a y q r α x
    let r₁ := rowError c v
    let δ := lineChange e t a y b q x
    let B := c.D₀ (fun n => deriv (lineSymm e t a y S q x n) 0)
    localLower e t a y b q r S x ν p α =
      p.χ ^ 2 * lowerMQ c (S (q x)) (η x) u r₁ δ +
      p.χ ^ 2 * (c.J * lowerJ c (S (q x)) B (η x) u (fun i => v (.y i)) r₁ δ) := by
  obtain ⟨_, hA, hM, hη⟩ := g.center
  have hb := column_realizes e t a y α h.regular h.graph h.ref
  dsimp only [localLower]
  rw [lower_sources_cancel hb p.j ν _ _ hA hM hη, mul_add]

end Cusp.StripNorm
