import Bridge
import Derivatives
import CompactGap

/-!
# Normal derivatives from the two evolution equations

For each fixed linear functional the same estimate applies to V and
to every Wᵢ. It supplies the last alternative in the first derivative
test for a coefficient multiplying ∂ₐH.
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
  {b : Symbols ι E} {Φ : T → D → ℝ}

variable (L : State ι E →L[ℝ] ℝ)

theorem from_evolution
    (h : Composition.Data μ P d N e t X u v K C)
    (ho : IsOpen U) (hku : K ⊆ U) (hs : ∀ z ∈ U, b.RegularAt z)
    (hy : ∀ i, y i ≠ t) (hJ : ∀ s z, (u s (X s z)).2.1.1 = P.J s z)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hgeo : ∀ β : List κ, β.length = N → Composition.Geometry μ P d e t X u v β (πH ι E))
    (hg : ∀ z ∈ K, Gap (b.coeff z))
    (hr : ∀ s z, ∀ᶠ w in 𝓝 (X s z), FromGraph.Evolution e t a y b (u s) (v s) (Φ s) w)
    (hn : α.length = N) :
    Composition.Recovered μ P d e t a X u v α (L.comp (H ι E)) :=
  recovered L h ho hku (fun z hz => (hs z hz).smooth) hg hy hJ
    (fun s z => (hr s z).mono fun _ hw => hw.onGraph) htop hn hgeo

theorem from_evolution_entry
    (h : Composition.Data μ P d N e t X u v K C)
    (ho : IsOpen U) (hku : K ⊆ U) (hs : ∀ z ∈ U, b.RegularAt z)
    (hy : ∀ i, y i ≠ t) (hJ : ∀ s z, (u s (X s z)).2.1.1 = P.J s z)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hgeo : ∀ β : List κ, β.length = N → Composition.Geometry μ P d e t X u v β (πH ι E))
    (hg : ∀ z ∈ K, Gap (b.coeff z))
    (hr : ∀ s z, ∀ᶠ w in 𝓝 (X s z), FromGraph.Evolution e t a y b (u s) (v s) (Φ s) w)
    (hn : α.length = N) (ha : a ≠ t) (J M : Q ι E → ℝ) {B : ℝ}
    (hd : ∀ i ∈ α, ∀ s z, ‖Commutator.directional e i (M ∘ u s) (X s z)‖ ≤ B) :
    Composition.Entry μ P d e t a X u v α J M (L.comp (H ι E)) B :=
  Or.inr (Or.inr (Or.inr ⟨ha,hd,Or.inr
    (from_evolution L h ho hku hs hy hJ htop hgeo hg hr hn)⟩))

end
end Cusp.NormalRows
