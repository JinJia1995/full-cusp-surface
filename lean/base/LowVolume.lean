import OtherRows
import LowMatch
import GeoDivergence

/-!
# Isolating the common volume terms below top order

Subtracting the spatial geometric divergence from the state contribution
allows the very same volume expression to be used at low and top orders.
The two occurrences of the geometric divergence cancel pointwise.
-/
namespace Cusp.StripNorm
open MeasureTheory Set Chain Frame Column
noncomputable section

variable {κ ι D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E} {ν : ℝ}

def stateOther (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : D → Q ι E) (S : Q ι E → LocalEnergy.Form E)
    (x : D) (ν : ℝ) (p : LowTest.Point f) (α : List κ) : ℝ :=
  let c := b.coeff (q x)
  let u := column (mixed e α (q-r) x)
  let path := lines e t a y b q r α x
  let metric := lineSymm e t a y S q x
  let F := p.j.lowFlux ν c u path metric
  p.χ ^ 2 * (p.j.lowSources ν c u (rowError c (lineData e t a y q r α x))
    (lineChange e t a y b q x) path metric -
      (deriv (F .a) 0 + ∑ i, deriv (F (.y i)) 0) -
      (directional e a (chartGeoFlux e q r b S α .a) x +
        ∑ i, directional e (y i) (chartGeoFlux e q r b S α (.y i)) x))

theorem split_low_volume (w s g v d : ℝ) :
    w * s + w * v = w * (s - g) + w * (v - d + (g + d)) := by ring

namespace Window
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {X : ℝ → Ω → D} {χ : Ω → ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {d N : ℕ}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem low_other_split (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (hχ : ∀ z, (p z).χ = χ z) (α : List κ) (z : Ω) :
    (lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)).other α =
      stateOther e t a y b q r S (X τ z) ν (p z) α +
      χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z)) := by
  have hg := baseSquare_smooth e α w.graph w.slab.field w.slab.position
    (h z).regular (w.metric _ (w.here τ ht z)) w.norm
  simp only [lowColumns, stateOther, hχ z, scalar_line e t hg, chartRemainder,
    chartDivergence, direction]
  exact split_low_volume _ _ _ _ _

variable [Fintype κ] [DecidableEq κ] {A₀ G₀ U₁ W₁ W₂ : ℝ}

def low_volume (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (hχ : ∀ z, (p z).χ = χ z)
    (hs : StateSources m d N t (μ τ) A₀ G₀ U₁ (W₁ - W₂)
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z))
      (fun z => stateOther e t a y b q r S (X τ z) ν (p z)))
    (hi : Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z)))) m)
    (hb : (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) ∂m) ≤ W₂) :
    OtherSources m d N t (μ τ) A₀ G₀ U₁ W₁
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)) :=
  hs.add_volume (F := fun z α => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
    chartDivergence e t a y q r b S α (X τ z)))
    (fun z α => w.low_other_split ht h p hχ α z) hi hb

/-- The common volume term loses four fifths of a power of the minimum
spacing. On a nonempty strip this fits in the lower order allowance
with exponent nine tenths. -/
def low_volume_cost [Nonempty Ω] {B₁ V₀ F ε : ℝ} (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (hχ : ∀ z, (p z).χ = χ z) (hV : 0 ≤ V₀)
    (hs : StateSources m d N t (μ τ) A₀ G₀ U₁
      ((B₁ - V₀) * (μ τ ^ (-(9:ℝ)/10) * F^2 + ε^2))
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z))
      (fun z => stateOther e t a y b q r S (X τ z) ν (p z)))
    (hi : Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z)))) m)
    (hb : (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) ∂m) ≤ V₀ * μ τ ^ (-(4:ℝ)/5) * F^2) :
    OtherSources m d N t (μ τ) A₀ G₀ U₁ (B₁ * (μ τ ^ (-(9:ℝ)/10) * F^2 + ε^2))
      (fun z => lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)) := by
  rw [sub_mul B₁ V₀] at hs
  refine w.low_volume ht h p hχ hs hi (hb.trans ?_)
  have h₁ : μ τ ≤ 1 := by
    obtain ⟨z⟩ := ‹Nonempty Ω›
    exact (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hV
  exact (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge (w.slab.pos τ ht) h₁ (by norm_num))
    (sq_nonneg F)).trans (le_add_of_nonneg_right (sq_nonneg ε))

end Window
end
end Cusp.StripNorm
