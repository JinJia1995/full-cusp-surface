import PrefixSlice
import JointEnergy
import ValueRate

/-!
# One value estimate on all slices satisfying the temporary bounds

Take as indices all times where the strip norm and the low derivatives
are within the prescribed bounds. These times need not form an interval.
Applying the composition estimate once to this family fixes its constant
before any particular time or word is selected.
-/

namespace Cusp.StripNorm.Window

open Set MeasureTheory Slice Weights Chain Frame
open scoped ContDiff
noncomputable section

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {C C₀ D₀ t₀ t₁ M H : ℝ}

/-- Membership records the time interval, the energy bound and the
low derivative bound in this order. -/
abbrev Admissible
    (_w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (radius : ℝ) :=
  {τ : ℝ // τ ∈ Icc t₀ t₁ ∧ stripSize m μ J d N e t X (q-r) (φ-ψ) τ ≤ 1 ∧
    envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius}

variable [Nonempty Ω]
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

def admissibleFamily (radius : ℝ) : Family (w.Admissible radius) Ω where
  μ s := μ s
  J s := J s
  F s := stripSize m μ J d N e t X (q-r) (φ-ψ) s
  pos s := w.slab.pos s s.property.1
  small s := (w.slab.one s s.property.1 s.property.2.1).small ()
  cont _ := w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  lo s := w.slab.lower s s.property.1
  hi s := w.slab.upper s s.property.1
  nonneg _ := stripSize_nonneg _ _ _ _ _ _ _ _ _ _ _
  boot s := s.property.2.1

theorem admissibleEnergy (radius : ℝ) :
    Energy m (w.admissibleFamily radius) d N e t (fun s => X s)
      (fun _ => q-r) (fun _ => φ-ψ) :=
  ⟨fun _ => w.slab.chart.comp (continuous_const.prodMk continuous_id),
    fun _ => w.slab.field, fun _ => w.slab.position, fun s =>
      (w.slab.energy s s.property.1 s.property.2.1).identity ()⟩

variable [CompactSpace Ω]

/-- The low derivatives of the graph difference are the first component
of those of the combined graph and position difference. -/
theorem admissibleSetup (hd : 2 ≤ d) (ht : 2 * s₀ d ≤ (N : ℝ)) (hv : Convex ℝ K)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (bg : ∀ α : List κ, α.length ≤ N → ∀ s ∈ Icc t₀ t₁, ∀ z, ‖mixed e α r (X s z)‖ ≤ C₀)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (radius : ℝ) :
    Setup m (w.admissibleFamily radius) d N e t (fun s => X s)
      (fun _ => q) (fun _ => r) (fun _ => φ-ψ) K B radius C₀ D₀ := by
  refine ⟨hd, ht, hv, fun _ => w.graph, fun _ => w.ref, fun s => w.here s s.property.1,
    fun s => there s s.property.1, fun α hα s => bg α hα s s.property.1,
    w.admissibleEnergy radius, ?_, ⟨hD, w.slab.spatial, w.slab.order,
      fun α hα s => emb s s.property.1 α hα⟩, fun s => w.spacing s s.property.1⟩
  intro α hα s z
  have hx := w.slab.low_iff.mp s.property.2.2 α hα z
  rw [join_mixed e α w.slab.field w.slab.position] at hx
  exact (norm_fst_le _).trans hx

variable [BorelSpace Ω] [IsFiniteMeasure m]

theorem admissibleData (hd : 2 ≤ d) (ht : 2 * s₀ d ≤ (N : ℝ))
    (hk : IsCompact K) (hv : Convex ℝ K)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (bg : ∀ α : List κ, α.length ≤ N → ∀ s ∈ Icc t₀ t₁, ∀ z, ‖mixed e α r (X s z)‖ ≤ C₀)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (radius : ℝ) :
    Composition.Data m (w.admissibleFamily radius) d N e t (fun s => X s)
      (fun _ => q) (fun _ => r) K (max C₀ (Embedding.constant B 1 radius D₀)) :=
  (w.admissibleSetup hd ht hv there bg hD emb radius).data hk

/-- The derivative word acts on the two value right hand sides. Keeping
the spacing in the norm avoids any power loss, also at order N. -/
theorem uniform_value [FiniteDimensional ℝ E] (hd : 2 ≤ d) (ht : 2 * s₀ d ≤ (N : ℝ))
    (hk : IsCompact K) (hv : Convex ℝ K) (ho : IsOpen W) (he : K ⊆ W)
    (hs : ∀ z ∈ W, b.RegularAt z)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (bg : ∀ α : List κ, α.length ≤ N → ∀ s ∈ Icc t₀ t₁, ∀ z, ‖mixed e α r (X s z)‖ ≤ C₀)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (radius : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q-r) (φ-ψ) τ ≤ 1 →
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius → ∀ β : List κ, β.length ≤ N →
      Exchange.weight (μ τ) (s₀ d) t β * Exchange.size m (J τ)
        (fun z => mixed e β ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)) ≤
        L * stripSize m μ J d N e t X (q-r) (φ-ψ) τ := by
  have hf : ContDiffOn ℝ ∞ (ValueRate.rhs b) W :=
    fun z hz => (ValueRate.rhs_smooth (hs z hz)).contDiffWithinAt
  have data := w.admissibleData hd ht hk hv there bg hD emb radius
  obtain ⟨L, hL, hl⟩ := data.uniform_local ho he hf
  exact ⟨L, hL, fun τ hτ hsize henv β hβ => hl β hβ ⟨τ, hτ, hsize, henv⟩⟩

end
end Cusp.StripNorm.Window
