import CentralMass
import LowTest

/-!
# The central mass in the lower order balance

For a single low derivative, the projected square and the square of
the component along the polarization add to the full Z square. After
weighting, the two terms in the balance therefore give the mass on
the fixed central set. Only the central indicator is needed outside it.
-/

namespace Cusp.LowTest.Columns
open Orders

theorem sum_squares {K E I : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Coercive.Family K E} (v : Columns f I)
    (T : Finset I) (β : I → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (v.x T β r)^2 + (v.y T β r)^2 =
      v.p.θ * weighted T β r (fun i => f.sq v.p.j.k (v.Z i) + (v.Y i)^2) := by
  rw [v.xsq T β r hr, v.ysq T β r hr]
  unfold weighted
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_add, v.p.lengths, mul_left_comm]

end Cusp.LowTest.Columns

namespace Cusp.StripNorm
open Set MeasureTheory Chain Frame LocalEnergy

variable {ι κ D E Ω K : Type*} [Fintype ι] [DecidableEq ι] [TopologicalSpace K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Coercive.Family K E}

/-- The longitudinal vector is identified before projection. The
transverse columns enter the balance through their total squared length. -/
structure CentralMatch (center : Set Ω) (N : ℕ) (e : κ → D) (X : Ω → D)
    (q r : D → Q ι E) (b : Normal.Symbols ι E) (S : Q ι E → Form E)
    (v : Ω → LowTest.Columns f (List κ)) : Prop where
  mask : ∀ z, (v z).p.θ = center.indicator (fun _ => 1) z
  form : ∀ z ∈ center, f.A (v z).p.j.k = S (q (X z))
  normal : ∀ z ∈ center, ∀ α : List κ, α.length < N →
    (v z).Z α = (b.coeff (q (X z))).Z (column (mixed e α (q-r) (X z)))
  transverse : ∀ z ∈ center, ∀ α : List κ, α.length < N →
    (v z).Y α ^ 2 =
      let y := (b.coeff (q (X z))).Y (column (mixed e α (q-r) (X z)))
      ∑ i, S (q (X z)) (y i) (y i)

namespace CentralMatch

variable {center : Set Ω} {N : ℕ} {e : κ → D} {q r : D → Q ι E}
  {b : Normal.Symbols ι E} {S : Q ι E → Form E} {v : Ω → LowTest.Columns f (List κ)}

theorem square {X : Ω → D} (h : CentralMatch center N e X q r b S v)
    {z : Ω} (hz : z ∈ center) {α : List κ} (ha : α.length < N) :
    f.sq (v z).p.j.k ((v z).Z α) + (v z).Y α ^ 2 =
      centralSquare e q r b S α (X z) := by
  simp only [Coercive.Family.sq, h.form z hz, h.normal z hz α ha, h.transverse z hz α ha,
    centralSquare, testedPair]

variable [DecidableEq κ] [Fintype κ] {X : ℝ → Ω → D} {μ : ℝ → ℝ} {τ : ℝ}

theorem pointwise (h : CentralMatch center N e (X τ) q r b S v)
    (d : ℕ) (t : κ) (hm : 0 ≤ μ τ) (z : Ω) :
    ((v z).x (lowWords κ N) (fun α => Bootstrap.exponent d α.length (α.count t)) (μ τ))^2 +
    ((v z).y (lowWords κ N) (fun α => Bootstrap.exponent d α.length (α.count t)) (μ τ))^2 =
      center.indicator (centralDensity μ d N e t X q r b S τ) z := by
  rw [(v z).sum_squares _ _ hm, h.mask z]
  by_cases hz : z ∈ center
  · rw [indicator_of_mem hz, indicator_of_mem hz, one_mul]
    unfold centralDensity Orders.combine Orders.weighted
    refine Finset.sum_congr rfl fun α ha => ?_
    exact congrArg (fun u : ℝ => μ τ ^ (2 * Bootstrap.exponent d α.length (α.count t)) * u)
      (h.square hz (mem_lowWords.mp ha))
  · rw [indicator_of_not_mem hz, indicator_of_not_mem hz, zero_mul]

theorem integral [MeasurableSpace Ω] {m : Measure Ω}
    (h : CentralMatch center N e (X τ) q r b S v)
    (d : ℕ) (t : κ) (hm : 0 ≤ μ τ) (hc : MeasurableSet center)
    (ix : Integrable (fun z => ((v z).x (lowWords κ N)
      (fun α => Bootstrap.exponent d α.length (α.count t)) (μ τ))^2) m)
    (iy : Integrable (fun z => ((v z).y (lowWords κ N)
      (fun α => Bootstrap.exponent d α.length (α.count t)) (μ τ))^2) m) :
    (∫ z, ((v z).x (lowWords κ N)
      (fun α => Bootstrap.exponent d α.length (α.count t)) (μ τ))^2 ∂m) +
    (∫ z, ((v z).y (lowWords κ N)
      (fun α => Bootstrap.exponent d α.length (α.count t)) (μ τ))^2 ∂m) =
      centralMass m center μ d N e t X q r b S τ := by
  rw [← integral_add ix iy, centralMass, ← integral_indicator hc]
  exact integral_congr_ae (ae_of_all _ (h.pointwise d t hm))

end CentralMatch
end Cusp.StripNorm
