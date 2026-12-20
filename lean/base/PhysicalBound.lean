import GraphBound
import ChartData
import PlaneState

/-!
# The normal estimate starting with a physical solution

All chart identities and the physical PDE are imposed near the slice.
The only top order unweighted estimate supplied as input is for the
complement of H. The conclusion is stated directly for ∂ₐ(V,W).
-/
namespace Cusp.NormalRows
open Column Normal Frame
open scoped ContDiff Topology
noncomputable section

variable {ι E κ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

open MeasureTheory Slice Weights
variable {D T Ω : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  [DecidableEq κ] {μ : Measure Ω} [IsFiniteMeasure μ] {P : Family T Ω}
  {d N : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : T → Ω → D} {u v : T → D → Q ι E} {K U : Set (Q ι E)}
  {C : ℝ} {α : List κ}
  [Fintype κ] {b : Symbols ι E} {Φ : T → D → ℝ}
  {l : D →L[ℝ] ℝ} {r : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}

namespace Region
variable (p : Region b K U)
include p

omit [FiniteDimensional ℝ E] [Fintype κ] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] in
theorem evolution_on_slice (h : Composition.Data μ P d N e t X u v K C)
    (hJ : ∀ s z, (u s (X s z)).2.1.1 = P.J s z)
    (hΦ : ∀ s, ContDiff ℝ ∞ (Φ s))
    (hc : ∀ s z, FromGraph.ChartData e t a y b (u s) (v s) (Φ s) l (r s) A U₀ (X s z)) :
    ∀ s z, ∀ᶠ w in 𝓝 (X s z), FromGraph.Evolution e t a y b (u s) (v s) (Φ s) w := by
  intro s z
  have hj : (u s (X s z)).2.1.1 ≠ 0 := by
    rw [hJ]
    exact ((P.pos s).trans_le (P.lo s z)).ne'
  have he : ∀ᶠ w in 𝓝 (X s z), u s w ∈ U :=
    (h.state s).continuous.continuousAt.preimage_mem_nhds
      (p.domain.mem_nhds (p.inside (h.here s z)))
  exact (hc s z).evolution (h.state s) (h.ref s) (hΦ s) hj (he.mono fun _ hw => p.smooth _ hw)

/-- Uniform over the family of slices, all words of length N, and
all choices of one occurrence to remove. The density is one. -/
theorem physical_bound
    (h : Composition.Data μ P d N e t X u v K C)
    (hy : ∀ i, y i ≠ t) (hJ : ∀ s z, (u s (X s z)).2.1.1 = P.J s z)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hgeo : ∀ β : List κ, β.length = N → Composition.Geometry μ P d e t X u v β (πH ι E))
    (hsmall : ∀ s z, ‖H ι E (u s (X s z))‖ ≤ p.radius)
    (hΦ : ∀ s, ContDiff ℝ ∞ (Φ s))
    (hc : ∀ s z, FromGraph.ChartData e t a y b (u s) (v s) (Φ s) l (r s) A U₀ (X s z)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : List κ, α.length = N → ∀ i ∈ α, ∀ s,
      Slice.weight P d N (α.count t) s *
        Exchange.size μ 1 (fun z => Chain.mixed e (α.erase i)
          (Chain.directional e a (H ι E ∘ u s)) (X s z)) ≤
        B * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  obtain ⟨B,hB,hb⟩ := p.normal_bound h hy hJ htop hgeo hsmall
    (p.evolution_on_slice h hJ hΦ hc)
  refine ⟨B,hB,fun α hn i hi s => ?_⟩
  have he (z : Ω) := shift_plane e α i a (h.state s) (h.ref s)
    ((hc s z).plane.mono fun _ hz => hz.1)
  specialize hb α hn i hi s
  simp only [he] at hb
  exact hb

end Region
end
end Cusp.NormalRows
