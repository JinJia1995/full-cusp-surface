import ChartSmooth
import SplitOrders
import FContinuity

/-!
# Lower order mass on the central strip

The sum of the two orthogonal pieces of Z has the same squared length
as Z itself. Thus the combined mass uses only Z and the uncorrected
transverse columns Y, with the form S and no factor of J. The region
of integration is fixed in the spatial coordinates of the chart.
-/
namespace Cusp.StripNorm
open Set MeasureTheory Chain Frame LocalEnergy
open scoped ContDiff
noncomputable section

variable {ι κ D E Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q r : D → Q ι E} {b : Normal.Symbols ι E} {S : Q ι E → Form E}

def centralSquare (e : κ → D) (q r : D → Q ι E) (b : Normal.Symbols ι E)
    (S : Q ι E → Form E) (α : List κ) (x : D) : ℝ :=
  let c := b.coeff (q x)
  let w := column (mixed e α (q-r) x)
  testedPair (S (q x)) (c.Z w) (c.Z w) (c.Y w)

theorem centralSquare_nonneg (e : κ → D) (q r : D → Q ι E)
    (b : Normal.Symbols ι E) (S : Q ι E → Form E) (α : List κ) (x : D)
    (hS : ∀ v, 0 ≤ S (q x) v v) : 0 ≤ centralSquare e q r b S α x := by
  unfold centralSquare
  exact testedPair_nonneg _ hS (hS _)

/-- Continuity after any continuous parametrization of the chart.
No lower bound on J is needed for the uncorrected columns. -/
theorem centralSquare_continuous {Z : Type*} [TopologicalSpace Z] {Y : Z → D}
    (e : κ → D) (α : List κ) (hY : Continuous Y)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hb : ∀ z, b.RegularAt (q (Y z))) (hS : ∀ z, ContinuousAt S (q (Y z))) :
    Continuous (fun z => centralSquare e q r b S α (Y z)) := by
  let c := fun z => b.coeff (q (Y z))
  let w := fun z => mixed e α (q-r) (Y z)
  have hw : Continuous w := (Composition.smooth e α (hq.sub hr)).continuous.comp hY
  have ht := hq.continuous.comp hY
  have hA : Continuous (fun z => S (q (Y z))) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hS z).comp (x := z) ht.continuousAt
  have hM : Continuous (fun z => (c z).M) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hm := (hb z).smooth.M.continuousAt.comp (x := z) ht.continuousAt
    exact hm
  have hC (i : ι) : Continuous (fun z => (c z).C i) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc := ((hb z).smooth.transverse i).continuousAt.comp (x := z) ht.continuousAt
    exact hc
  have hy (i : ι) : Continuous (fun z => (c z).Y (column (w z)) i) :=
    ((continuous_apply i).comp hw.snd.snd.snd).sub
      (((continuous_apply i).comp hw.snd.fst.snd).smul ht.snd.snd.fst)
  have hz : Continuous (fun z => (c z).Z (column (w z))) :=
    (hM.clm_apply hw.snd.snd.fst).add (continuous_finset_sum _ fun i _ =>
      (hC i).clm_apply (hy i))
  exact testedPair_cont hA hz hz hy

variable [DecidableEq κ] [Fintype κ]

def centralDensity (μ : ℝ → ℝ) (d N : ℕ) (e : κ → D) (t : κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (b : Normal.Symbols ι E) (S : Q ι E → Form E) (τ : ℝ) : Ω → ℝ :=
  Orders.combine (lowWords κ N) (fun α => Bootstrap.exponent d α.length (α.count t)) (μ τ)
    (fun α z => centralSquare e q r b S α (X τ z))

theorem centralDensity_nonneg (μ : ℝ → ℝ) (d N : ℕ) (e : κ → D) (t : κ)
    (X : ℝ → Ω → D) (q r : D → Q ι E) (b : Normal.Symbols ι E) (S : Q ι E → Form E)
    (τ : ℝ) (hm : 0 ≤ μ τ) (hS : ∀ z v, 0 ≤ S (q (X τ z)) v v) (z : Ω) :
    0 ≤ centralDensity μ d N e t X q r b S τ z :=
  Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hm _)
    (centralSquare_nonneg e q r b S α (X τ z) (hS z))

variable [MeasurableSpace Ω]

def centralMass (m : Measure Ω) (center : Set Ω) (μ : ℝ → ℝ) (d N : ℕ)
    (e : κ → D) (t : κ) (X : ℝ → Ω → D) (q r : D → Q ι E) (b : Normal.Symbols ι E)
    (S : Q ι E → Form E) (τ : ℝ) : ℝ :=
  ∫ z, centralDensity μ d N e t X q r b S τ z ∂m.restrict center

theorem centralMass_nonneg (m : Measure Ω) (center : Set Ω) (μ : ℝ → ℝ)
    (d N : ℕ) (e : κ → D) (t : κ) (X : ℝ → Ω → D) (q r : D → Q ι E)
    (b : Normal.Symbols ι E) (S : Q ι E → Form E) (τ : ℝ) (hm : 0 ≤ μ τ)
    (hS : ∀ z v, 0 ≤ S (q (X τ z)) v v) :
    0 ≤ centralMass m center μ d N e t X q r b S τ :=
  integral_nonneg (centralDensity_nonneg μ d N e t X q r b S τ hm hS)

variable [TopologicalSpace Ω] {μ : ℝ → ℝ} {X : ℝ → Ω → D} {t₀ t₁ : ℝ}

omit [MeasurableSpace Ω] in
theorem centralDensity_continuous (d N : ℕ) (e : κ → D) (t : κ)
    (hμ : ContinuousOn μ (Icc t₀ t₁)) (hp : ∀ τ ∈ Icc t₀ t₁, 0 < μ τ)
    (hX : Continuous (Function.uncurry X)) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hb : ∀ τ ∈ Icc t₀ t₁, ∀ z, b.RegularAt (q (X τ z)))
    (hS : ∀ τ ∈ Icc t₀ t₁, ∀ z, ContinuousAt S (q (X τ z))) :
    Continuous (fun p : Icc t₀ t₁ × Ω => centralDensity μ d N e t X q r b S p.1 p.2) := by
  have hx : Continuous (fun p : Icc t₀ t₁ × Ω => X p.1 p.2) :=
    hX.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  unfold centralDensity Orders.combine
  refine continuous_finset_sum _ fun α _ => Continuous.mul ?_ ?_
  · exact (hμ.restrict.comp continuous_fst).rpow_const
      (fun p => Or.inl (hp p.1 p.1.property).ne')
  · exact centralSquare_continuous e α hx hq hr
      (fun p => hb p.1 p.1.property p.2) (fun p => hS p.1 p.1.property p.2)

variable [BorelSpace Ω] [CompactSpace Ω]

/-- Compactness gives a common bound on the integrand over the closed
time interval. Restricting the measure keeps the center fixed. -/
theorem centralMass_continuous (m : Measure Ω) [IsFiniteMeasure m] (center : Set Ω)
    (d N : ℕ) (e : κ → D) (t : κ)
    (hμ : ContinuousOn μ (Icc t₀ t₁)) (hp : ∀ τ ∈ Icc t₀ t₁, 0 < μ τ)
    (hX : Continuous (Function.uncurry X)) (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hb : ∀ τ ∈ Icc t₀ t₁, ∀ z, b.RegularAt (q (X τ z)))
    (hS : ∀ τ ∈ Icc t₀ t₁, ∀ z, ContinuousAt S (q (X τ z))) :
    ContinuousOn (centralMass m center μ d N e t X q r b S) (Icc t₀ t₁) := by
  apply continuousOn_iff_continuous_restrict.mpr
  exact continuous_parametric_integral (m.restrict center)
    (g := fun (τ : Icc t₀ t₁) => centralDensity μ d N e t X q r b S τ)
    (centralDensity_continuous d N e t hμ hp hX hq hr hb hS)

end
end Cusp.StripNorm
