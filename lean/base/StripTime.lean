import GraphPoint
import FContinuity

/-!
# The norm and the pointwise estimates on a regular time interval

The spacetime functions u and f do not depend on the choice of slice.
We construct a family with one member at a time, after verifying the
temporary energy bound there. The full norm and the low order maximum
are defined without this bound.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
open Set

variable {κ D Ω : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {d N : ℕ}
  {e : κ → D} {t : κ} {X : ℝ → Ω → D} {u : D → Q ι E} {f : D → ℝ}
  {B : Finset (List κ)} {C a b c I r R : ℝ}

structure Slab (m : Measure Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ) (d N : ℕ)
    (e : κ → D) (t : κ) (X : ℝ → Ω → D) (u : D → Q ι E) (f : D → ℝ)
    (B : Finset (List κ)) (C a b : ℝ) : Prop where
  room : 8 * sob d ≤ N
  field : ContDiff ℝ ∞ u
  position : ContDiff ℝ ∞ f
  chart : Continuous (Function.uncurry X)
  velocity : ∀ s ∈ Icc a b, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s
  spacing : Continuous (Function.uncurry J)
  minimum : ContinuousOn μ (Icc a b)
  pos : ∀ s ∈ Icc a b, 0 < μ s
  lower : ∀ s ∈ Icc a b, ∀ z, μ s ≤ J s z
  upper : ∀ s ∈ Icc a b, ∀ z, J s z ≤ 1
  constant : 0 ≤ C
  spatial : ∀ β ∈ B, t ∉ β
  order : ∀ β ∈ B, β.length ≤ sob d
  embedding : ∀ s ∈ Icc a b, ∀ γ : List κ, γ.length + sob d ≤ N → ∀ z,
    ‖mixed e γ (join u f) (X s z)‖ ≤ C *
      ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β (mixed e γ (join u f)) (X s y))

namespace Slab
variable (h : Slab m μ J d N e t X u f B C a b)
include h

omit [DecidableEq κ] [Fintype κ] [Nonempty Ω] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem jpos (s : ℝ) (hs : s ∈ Icc a b) (z : Ω) : 0 < J s z :=
  (h.pos s hs).trans_le (h.lower s hs z)

omit [Nonempty Ω] in
theorem norm_continuous : ContinuousOn (stripSize m μ J d N e t X u f) (Icc a b) :=
  strip_continuous m d N e t h.minimum h.pos h.spacing h.jpos h.chart h.field h.position

omit [Nonempty Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem low_continuous : Continuous (envelope d e (join u f) X) :=
  envelope_cont d e (join_smooth h.field h.position) h.chart

omit [BorelSpace Ω] [IsFiniteMeasure m] in
theorem low_iff {s L : ℝ} : envelope d e (join u f) X s ≤ L ↔
    ∀ γ : List κ, γ.length < 7 * sob d → ∀ z, ‖mixed e γ (join u f) (X s z)‖ ≤ L :=
  envelope_le d e (join_smooth h.field h.position) h.chart

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
def one (s : ℝ) (hs : s ∈ Icc a b) (hb : stripSize m μ J d N e t X u f s ≤ 1) : Family Unit Ω where
  μ _ := μ s
  J _ := J s
  F _ := stripSize m μ J d N e t X u f s
  pos _ := h.pos s hs
  small _ := (h.lower s hs (Classical.arbitrary Ω)).trans (h.upper s hs _)
  cont _ := h.spacing.comp (continuous_const.prodMk continuous_id)
  lo _ := h.lower s hs
  hi _ := h.upper s hs
  nonneg _ := stripSize_nonneg _ _ _ _ _ _ _ _ _ _ _
  boot _ := hb

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem energy (s : ℝ) (hs : s ∈ Icc a b) (hb : stripSize m μ J d N e t X u f s ≤ 1) :
    Energy m (h.one s hs hb) d N e t (fun _ => X s) (fun _ => u) (fun _ => f) :=
  ⟨fun _ => h.chart.comp (continuous_const.prodMk continuous_id), fun _ => h.field,
    fun _ => h.position, fun _ => (stripSize_sq m μ J d N e t X u f s (h.jpos s hs)).symm⟩

/-- Only the derivative estimates used at the point s require a
temporary energy bound. The maximum over labels is never differentiated. -/
theorem low_derivative (s : ℝ) (hs : s ∈ Icc a b) (hb : stripSize m μ J d N e t X u f s ≤ 1)
    (γ : List κ) (hγ : γ.length < 7 * sob d) (z : Ω) :
    ‖mixed e (γ ++ [t]) (join u f) (X s z)‖ ≤
      C * B.card * μ s ^ (-1/2 : ℝ) * stripSize m μ J d N e t X u f s := by
  have he : Embedding.Spatial m d N t e (fun _ : Unit => X s) (fun _ => join u f) B C :=
    ⟨h.constant,h.spatial,h.order,fun β hβ _ => h.embedding s hs β hβ⟩
  exact (h.energy s hs hb).low_time he h.room γ hγ () z

theorem time_bound {v : ℝ} (hv : v ∈ Icc a b) (hr : R ≤ 1)
    (hf : ∀ s ∈ Icc a v, stripSize m μ J d N e t X u f s ≤ R)
    (γ : List κ) (hγ : γ.length < 7 * sob d) (s : ℝ) (hs : s ∈ Ico a v) (z : Ω) :
    ‖mixed e (γ ++ [t]) (join u f) (X s z)‖ ≤
      (C * B.card * R) * μ s ^ (-(1:ℝ)/2) := by
  have hi := Ico_subset_Icc_self hs
  have h0 := hf s hi
  have h1 : s ∈ Icc a b := ⟨hi.1,hi.2.trans hv.2⟩
  refine (h.low_derivative s h1 (h0.trans hr) γ hγ z).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0
    (mul_nonneg h.constant (Nat.cast_nonneg _))) (Real.rpow_pos_of_pos (h.pos s h1) _).le

end Slab
end
end Cusp.StripNorm
