import StripTime
import Regular

/-!
# First contact for the full strip energy and low derivatives

The input is an energy balance on each closed interval where both
temporary inequalities hold. The functions in these inequalities
are defined from a single pair of spacetime fields. We integrate their
low derivatives at fixed spatial labels, before taking the maximum.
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

structure OnStrip (Λ Ξ : Type*) (m : Measure Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ)
    (d N : ℕ) (e : κ → D) (t : κ) (X : ℝ → Ω → D) (u : D → Q ι E) (f : D → ℝ)
    (B : Finset (List κ)) (C a b c I r R : ℝ) : Prop where
  slab : Slab m μ J d N e t X u f B C a b
  rate : 0 ≤ R
  small : R ≤ 1/2
  speed : 0 < c
  radius : 0 < r
  threshold : I + 2 * (C * B.card * R) / c ≤ r / 2
  init : stripSize m μ J d N e t X u f a < 1
  start : envelope d e (join u f) X a ≤ I
  supply : ∀ v ∈ Icc a b, (∀ s ∈ Icc a v,
      stripSize m μ J d N e t X u f s ≤ 1 ∧ envelope d e (join u f) X s ≤ r) →
    ∃ g : Regular.Segment m Λ Ξ (stripSize m μ J d N e t X u f) μ a v c R,
      g.d = d ∧ g.N = (N : ℝ) ∧ ∀ s ∈ Icc a v, g.J s = J s

namespace OnStrip
variable {Λ Ξ : Type*} (w : OnStrip Λ Ξ m μ J d N e t X u f B C a b c I r R)
include w

theorem improve (v : ℝ) (hv : v ∈ Icc a b)
    (tmp : ∀ s ∈ Icc a v, stripSize m μ J d N e t X u f s ≤ 1 ∧
      envelope d e (join u f) X s ≤ r) :
    stripSize m μ J d N e t X u f v ≤ R ∧
    envelope d e (join u f) X v ≤ I + 2 * (C * B.card * R) / c := by
  have hf (s : ℝ) (hs : s ∈ Icc a v) : stripSize m μ J d N e t X u f s ≤ R := by
    obtain ⟨g,_⟩ := w.supply s ⟨hs.1,hs.2.trans hv.2⟩
      (fun τ ht => tmp τ ⟨ht.1,ht.2.trans hs.2⟩)
    exact le_of_sq_le_sq g.estimate.2 w.rate
  obtain ⟨g,_⟩ := w.supply v hv tmp
  refine ⟨hf v ⟨hv.1,le_rfl⟩,w.slab.low_iff.mpr ?_⟩
  intro γ hγ
  exact g.clock.slice_initial (e := e) (t := t) (X := X) γ
    (join_smooth w.slab.field w.slab.position)
    (fun s hs => w.slab.velocity s ⟨hs.1,hs.2.trans hv.2⟩)
    (mul_nonneg (mul_nonneg w.slab.constant (Nat.cast_nonneg _)) w.rate)
    (w.slab.time_bound hv (w.small.trans (by norm_num)) hf γ hγ)
    (w.slab.low_iff.mp w.start γ hγ) v ⟨hv.1,le_rfl⟩

/-- The improved bounds hold without assuming either temporary
inequality on the whole interval. -/
theorem closes : ∀ v ∈ Icc a b,
    stripSize m μ J d N e t X u f v ≤ R ∧
    envelope d e (join u f) X v ≤ I + 2 * (C * B.card * R) / c := by
  let G := fun s => max (stripSize m μ J d N e t X u f s - 1) (envelope d e (join u f) X s - r)
  have cg : ContinuousOn G (Icc a b) :=
    (w.slab.norm_continuous.sub continuousOn_const).sup
      (w.slab.low_continuous.continuousOn.sub continuousOn_const)
  have hR : R < 1 := w.small.trans_lt (by norm_num)
  have hL := w.threshold.trans_lt (half_lt_self w.radius)
  have h0 : 0 ≤ 2 * (C * (B.card : ℝ) * R) / c :=
    div_nonneg (mul_nonneg (by norm_num)
      (mul_nonneg (mul_nonneg w.slab.constant (Nat.cast_nonneg _)) w.rate)) w.speed.le
  have hi : G a < 0 := max_lt (sub_neg.mpr w.init)
    (sub_neg.mpr (w.start.trans_lt ((le_add_of_nonneg_right h0).trans_lt hL)))
  have decode (v : ℝ) (h : ∀ s ∈ Icc a v, G s ≤ 0) :
      ∀ s ∈ Icc a v, stripSize m μ J d N e t X u f s ≤ 1 ∧
        envelope d e (join u f) X s ≤ r := by
    intro s hs
    obtain ⟨hu,hl⟩ := max_le_iff.mp (h s hs)
    exact ⟨sub_nonpos.mp hu, sub_nonpos.mp hl⟩
  have step (v : ℝ) (hv : v ∈ Icc a b) (h : ∀ s ∈ Icc a v, G s ≤ 0) : G v < 0 := by
    obtain ⟨hu,hl⟩ := w.improve v hv (decode v h)
    exact max_lt (sub_neg.mpr (hu.trans_lt hR)) (sub_neg.mpr (hl.trans_lt hL))
  have strict := Continuation.first_contact cg hi step
  intro v hv
  exact w.improve v hv (decode v (fun s hs => (strict s ⟨hs.1, hs.2.trans hv.2⟩).le))

/-- The estimate is uniform as the smallest spacing tends to zero.
The interval ends while the spacing is still positive. -/
theorem modulus {v ℓ : ℝ} (hv : v ∈ Icc a b) (hℓ : ℓ ∈ Icc a v)
    (γ : List κ) (hγ : γ.length < 7 * sob d) (z : Ω) :
    ‖mixed e γ (join u f) (X v z) - mixed e γ (join u f) (X ℓ z)‖ ≤
      (2 * (C * B.card * R) / c) * Real.sqrt (((1+1/20)*c) * (v-ℓ)) := by
  have hs (s : ℝ) (ht : s ∈ Icc a v) := w.closes s ⟨ht.1,ht.2.trans hv.2⟩
  have hr : R ≤ 1 := w.small.trans (by norm_num)
  obtain ⟨g,_⟩ := w.supply v hv (fun s ht => ⟨(hs s ht).1.trans hr,
    (hs s ht).2.trans (w.threshold.trans (half_le_self w.radius.le))⟩)
  exact g.clock.slice_drop (e := e) (t := t) (X := X) γ
    (join_smooth w.slab.field w.slab.position)
    (fun s ht => w.slab.velocity s ⟨ht.1,ht.2.trans hv.2⟩)
    (mul_nonneg (mul_nonneg w.slab.constant (Nat.cast_nonneg _)) w.rate)
    (w.slab.time_bound hv hr (fun s ht => (hs s ht).1) γ hγ)
    hℓ.1 hℓ.2 le_rfl (g.spacing_drop hℓ) z

end OnStrip
end
end Cusp.StripNorm
