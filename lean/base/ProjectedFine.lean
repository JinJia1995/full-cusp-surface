import RawFirst
import FineSlice
import FineFamily

/-!
# Fine row estimates from the full strip norm

The reference contributes derivatives through order N + 1 and coefficient
derivatives through order N. For the actual graph the first derivative
bound follows from the strip hypotheses. At each output coordinate we
take a common bound for these quantities and the first coefficient hits,
before reconstructing the three arrays.
-/

namespace Cusp.StripNorm.Frozen
open Frame Chain
open scoped ContDiff

variable {κ ι E D Ω T : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- Only the reference enters these two bounds. The coefficient bound
is for each fixed output functional and may depend on that functional. -/
structure ReferenceBounds [DecidableEq κ] [DecidableEq ι]
    (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (X : T → Ω → D) (r : T → D → Q ι E) (N : ℕ) : Prop where
  jet : ∃ C : ℝ, ∀ β : List κ, β.length ≤ N + 1 → ∀ s z,
    ‖mixed e β (r s) (X s z)‖ ≤ C
  coeff : ∀ Λ : Output ι E →L[ℝ] ℝ, ∃ C : ℝ, ∀ α : List κ, α.length = N → ∀ i s z,
    ‖mixed e α (entry b t a y Λ i ∘ r s) (X s z)‖ ≤ C

/-- Projecting a mixed derivative onto any fixed input coordinate costs
at most the sum of the operator norms of all coordinate functionals. -/
theorem component_estimate (e : κ → D) (β : List κ) {u : D → Q ι E}
    (hu : ContDiff ℝ ∞ u) (i : Index κ ι E) {x : D} {R : ℝ}
    (h : ‖mixed e β u x‖ ≤ R) :
    ‖mixed e β (component i ∘ u) x‖ ≤ (∑ k : Index κ ι E, ‖component k‖) * R := by
  rw [ValuePair.project e β hu]
  have hi : ‖component i‖ ≤ ∑ k : Index κ ι E, ‖component k‖ :=
    Finset.single_le_sum (f := fun k : Index κ ι E => ‖component k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  exact ((component i).le_opNorm _).trans
    (mul_le_mul hi h (norm_nonneg _) ((norm_nonneg (component i)).trans hi))

end Cusp.StripNorm.Frozen

namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Frame Frozen Weights
open scoped ContDiff

variable {ι E κ D Ω T : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {e : κ → D} {t a : κ} {y : ι → κ} {X : T → Ω → D}
  {q r : T → D → Q ι E} {φ ψ : T → D → ℝ}
  {K U : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ R : ℝ}
  {b : Normal.Symbols ι E} {l : D →L[ℝ] ℝ} {r₀ : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}

/-- The identities for the scalar projections suffice. No bounds or
continuity assumptions on the jet family itself are needed. -/
theorem projected_fine (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s))
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z))
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t) (hL : L ≤ p.radius)
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤ R * Real.sqrt (P.J s z))
    (hr : ReferenceBounds e t a y b X r N)
    (j : T → List κ → Ω → TopTest.Jet ι E)
    (heq : ∀ Λ : Output ι E →L[ℝ] ℝ, ∀ α : List κ, α.length = N → ∀ s z,
      Λ (pack (j s α z)) = Composition.corrected e t Prod.fst α (entry b t a y Λ)
        component (Λ ∘ forcing b) (πH ι E) (q s) (r s) (X s z)) :
    ∃ Bf : ℝ, 0 ≤ Bf ∧ ∀ α : List κ, α.length = N → ∀ s,
      Integrable (fun z => (j s α z).fineRows) m ∧
      Exchange.weight (P.μ s) (s₀ d) t α ^ 2 * (∫ z, (j s α z).fineRows ∂m) ≤
        Bf * (P.μ s) ^ (-(3 : ℝ)/5) * (P.F s) ^ 2 := by
  obtain ⟨Cr, hCr⟩ := hr.jet
  let D₁ := ∑ k : Index κ ι E, ‖component k‖
  apply fine_family m P d N t j
  intro i
  obtain ⟨Ca, hCa⟩ := hr.coeff (coord i)
  obtain ⟨Cf, hCf, hf⟩ := h.raw_first p hφ hc hta hy hL (coord i) hj
  let M := max (max Cf Ca) (max (D₁ * Cr) (D₁ * (L + C)))
  have hfM : Cf ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have haM : Ca ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hrM : D₁ * Cr ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hgM : D₁ * (L + C) ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine fine_slice (h.data p.compact) p.domain p.inside p.smooth a y (coord i) j
    (hCf.trans hfM) ?_ ?_ ?_ h.top (hf M hfM) (fun _ hn => h.energy.geom_control hn.le)
    (heq (coord i))
  · intro k β hn s z
    exact (component_estimate e β (h.ref s) k (hCr β hn s z)).trans hrM
  · intro α hn k s z
    exact (hCa α hn k s z).trans haM
  · intro k s z
    exact (component_estimate e [k.1] (h.field s) k (h.gradient k.1 s z)).trans hgM

end Cusp.StripNorm.Setup
