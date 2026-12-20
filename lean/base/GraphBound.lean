import UniformNormal
import SmallShift

/-!
# A fixed neighborhood of the reference plane

The assumption on the solution is the smallness of H on each slice.
It implies the shifted inverse estimate everywhere on the smaller
convex compact set used in the proof. There is no lower bound on the
reference spacing and no independent assumption on a solved matrix.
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

/-- The radius depends only on the primitive symbols and the compact
set. The actual solution, time interval and energy constant do not
enter its definition. -/
structure Region (b : Symbols ι E) (K U : Set (Q ι E)) : Prop where
  compact : IsCompact K
  domain : IsOpen U
  inside : K ⊆ U
  smooth : ∀ z ∈ U, b.RegularAt z
  simple : ∀ z ∈ K, ∃ B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
    Inverse.Normal b.ℓ.toLinearMap (b.R (Symbols.uk z)) (b.M (Symbols.uk z)).toLinearMap B

namespace Region
variable (p : Region b K U)
include p

theorem neighborhood :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ small_set K ε, Nonempty (Gap (b.coeff z)) := by
  have hs : ∀ z ∈ K, b.RegularAt z := fun z hz => p.smooth z (p.inside hz)
  obtain ⟨δ,hδ,hg⟩ := b.compact_gap p.compact hs p.simple
  obtain ⟨ε,hε,he⟩ := b.shift_small p.compact hs hδ
  exact ⟨ε,hε,fun z hz => hg z hz.1 (he z hz.1 hz.2)⟩

def radius : ℝ := p.neighborhood.choose

theorem positive : 0 < p.radius := p.neighborhood.choose_spec.1

theorem admissible (z : Q ι E) (hz : z ∈ small_set K p.radius) :
    Nonempty (Gap (b.coeff z)) := p.neighborhood.choose_spec.2 z hz

omit [Fintype κ] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure μ] in
theorem restrict_data (h : Composition.Data μ P d N e t X u v K C)
    (hsmall : ∀ s z, ‖H ι E (u s (X s z))‖ ≤ p.radius)
    (hplane : ∀ s z, H ι E (v s (X s z)) = 0) :
    Composition.Data μ P d N e t X u v (small_set K p.radius) C := by
  refine ⟨h.dim, small_set_compact h.comp _, small_set_convex h.convex _, h.cont, h.state,
    h.ref, fun s z => ⟨h.here s z,hsmall s z⟩, ?_, h.background, h.bounds⟩
  intro s z
  refine ⟨h.there s z, ?_⟩
  change ‖H ι E (v s (X s z))‖ ≤ p.radius
  rw [hplane, norm_zero]
  exact p.positive.le

/-- The estimate for one recovered label derivative of the entire state.
All derivative words share one constant. -/
theorem normal_bound
    (h : Composition.Data μ P d N e t X u v K C)
    (hy : ∀ i, y i ≠ t) (hJ : ∀ s z, (u s (X s z)).2.1.1 = P.J s z)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hgeo : ∀ β : List κ, β.length = N → Composition.Geometry μ P d e t X u v β (πH ι E))
    (hsmall : ∀ s z, ‖H ι E (u s (X s z))‖ ≤ p.radius)
    (hr : ∀ s z, ∀ᶠ w in 𝓝 (X s z), FromGraph.Evolution e t a y b (u s) (v s) (Φ s) w) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : List κ, α.length = N → ∀ i ∈ α, ∀ s,
      Slice.weight P d N (α.count t) s *
        Exchange.size μ 1 (fun z => H ι E (Chain.mixed e (Exchange.shift i a α)
          (u s - v s) (X s z))) ≤ B * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  have hplane (s : T) (z : Ω) := (hr s z).self_of_nhds.plane.self_of_nhds.1
  have hd := p.restrict_data h hsmall hplane
  exact uniform_evolution hd p.domain (fun _ hz => p.inside hz.1) p.smooth hy hJ htop hgeo
    (fun z hz => (p.admissible z hz).some) hr

end Region
end
end Cusp.NormalRows
