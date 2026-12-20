import SliceData
import PhysicalBound
import LowPoint
import SpatialHits

/-!
# From the full strip norm to the normal and spatial estimates

The only pointwise bound on a derivative of the perturbation in Setup
is below the low order threshold. The remaining pointwise bounds follow
from the spatial embedding and the single identity defining the energy.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {κ D Ω T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u q r : T → D → Q ι E} {f φ ψ : T → D → ℝ}
  {α : List κ}
  [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]
variable {K U : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}

structure Setup (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (q r : T → D → Q ι E) (f : T → D → ℝ) (K : Set (Q ι E))
    (B : Finset (List κ)) (L C D₀ : ℝ) : Prop where
  dim : 2 ≤ d
  top : 2*s₀ d ≤ (N : ℝ)
  convex : Convex ℝ K
  field : ∀ s, ContDiff ℝ ∞ (q s)
  ref : ∀ s, ContDiff ℝ ∞ (r s)
  here : ∀ s z, q s (X s z) ∈ K
  there : ∀ s z, r s (X s z) ∈ K
  background : ∀ α : List κ, α.length ≤ N → ∀ s z, ‖mixed e α (r s) (X s z)‖ ≤ C
  energy : Energy m P d N e t X (fun s => q s - r s) f
  low : ∀ α : List κ, α.length < 7 * sob d → ∀ s z, ‖mixed e α (q s - r s) (X s z)‖ ≤ L
  embedding : Embedding.Spatial m d N t e X (fun s => q s - r s) B D₀
  spacing : ∀ s z, (q s (X s z)).2.1.1 = P.J s z

namespace Setup
variable (h : Setup m P d N e t X q r f K B L C D₀)
include h

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem room : 8 * sob d ≤ N := by
  have he := h.top
  unfold s₀ at he
  have hn : (8 : ℝ) * (sob d : ℝ) ≤ N := by linarith [Nat.cast_nonneg (α := ℝ) (sob d)]
  exact_mod_cast hn

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem gradient (j : κ) (s : T) (z : Ω) :
    ‖mixed e [j] (q s) (X s z)‖ ≤ L + C := by
  have hs : 1 < 7 * sob d := by unfold sob; omega
  have hn : 1 ≤ N := by have := h.room; unfold sob at *; omega
  have hv := h.low [j] hs s z
  rw [Chain.mixed_sub e [j] (h.field s) (h.ref s), Pi.sub_apply] at hv
  have he := (norm_add_le (mixed e [j] (q s) (X s z) - mixed e [j] (r s) (X s z))
    (mixed e [j] (r s) (X s z))).trans (add_le_add hv (h.background [j] hn s z))
  rwa [sub_add_cancel] at he

theorem data (hk : IsCompact K) :
    Composition.Data m P d N e t X q r K (max C (Embedding.constant B 1 L D₀)) := by
  have he : Embedding.Estimates m P d N t e X (fun s => q s - r s) B 1 L D₀ := by
    refine ⟨h.energy.chart, zero_le_one, h.embedding.embedding_nonneg, h.embedding.spatial,
      h.embedding.order, ?_, h.low, fun α _ hn => h.embedding.embedding α hn⟩
    intro α hn s
    rw [one_mul]
    exact h.energy.weighted α hn s
  exact ⟨h.dim,hk,h.convex,h.energy.chart,h.field,h.ref,h.here,h.there,
    fun α hn s z => (h.background α hn s z).trans (le_max_left _ _),
    Embedding.Difference.bounds ⟨h.field,h.ref,B,1,L,D₀,he,le_max_right _ _⟩⟩

theorem spatial_hits {R : ℝ} (hR : 0 ≤ R)
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤ R * Real.sqrt (P.J s z))
    (hn : α.length < N) (s : T) :
    Slice.weight P d α.length (α.count t) s *
      Exchange.size m 1 (fun z => SpatialHits.H e t α (q s) (r s) (X s z)) ≤
      (N : ℝ) * R * P.μ s ^ (-3/10 : ℝ) * P.F s :=
  SpatialHits.bound h.field h.ref h.energy.chart hR hj h.energy.weighted hn s

end Setup

variable [DecidableEq ι] [FiniteDimensional ℝ E] {b : Normal.Symbols ι E}
    {a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ} {r₀ : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}

theorem Setup.physical (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s))
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z))
    (hy : ∀ i, y i ≠ t) (hL : L ≤ p.radius) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length = N → ∀ i ∈ α, ∀ s,
      Slice.weight P d N (α.count t) s *
        Exchange.size m 1 (fun z => mixed e (α.erase i)
          (directional e a (H ι E ∘ q s)) (X s z)) ≤
        R * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  refine p.physical_bound (h.data p.compact) hy h.spacing h.top
    (fun _ hn => h.energy.geom_control hn.le) ?_ hφ hc
  intro s z
  have hv := h.low [] (by simp [sob]) s z
  have h0 := (hc s z).plane.self_of_nhds.1
  have he : H ι E (q s (X s z)) = H ι E ((q s - r s) (X s z)) := by
    rw [Pi.sub_apply, map_sub, h0, sub_zero]
  rw [he]
  exact (norm_snd_le _).trans ((norm_snd_le _).trans (hv.trans hL))

end
end Cusp.StripNorm
