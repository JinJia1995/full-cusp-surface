import FullBound
import StripClosure

/-!
# Slice estimates after closing the temporary bounds

The closed estimate supplies the energy threshold, the derivative order
and the bound on the low derivatives. The chart range and reference
estimates are separate data. The embedding in Slab acts on the pair
(q − r, f). Its right side still contains f, so we also give a reduction
of the embedding for q − r alone to the scalar spatial inequality.
-/
namespace Cusp.StripNorm.OnStrip
open Set MeasureTheory Slice Weights Chain Frame
open scoped ContDiff
noncomputable section

variable {ι E κ D Ω Λ Ξ : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {d N : ℕ}
  {e : κ → D} {t : κ} {X : ℝ → Ω → D} {u q r : D → Q ι E} {f : D → ℝ}
  {B : Finset (List κ)} {C a b c I radius R C₀ D₀ : ℝ} {K : Set (Q ι E)}

section Closed
variable (w : OnStrip Λ Ξ m μ J d N e t X u f B C a b c I radius R)
include w

theorem boot (s : ℝ) (hs : s ∈ Icc a b) : stripSize m μ J d N e t X u f s ≤ 1 :=
  (w.closes s hs).1.trans (w.small.trans (by norm_num))

/-- The order in the supplied energy balance already exceeds the
threshold in Setup. Only the sign of the additional cost matters here. -/
theorem top_order (s : ℝ) (hs : s ∈ Icc a b) : 2 * s₀ d ≤ (N : ℝ) := by
  obtain ⟨g,hd,hn,_⟩ := w.supply s hs (by
    intro τ hτ
    have hτ' : τ ∈ Icc a b := ⟨hτ.1,hτ.2.trans hs.2⟩
    exact ⟨w.boot τ hτ', (w.closes τ hτ').2.trans (w.threshold.trans
      (half_le_self w.radius.le))⟩)
  have ht := g.hN
  rw [hd, hn] at ht
  have hcost := div_nonneg g.hL (mul_nonneg zero_le_two g.hc.le)
  have hpos : 0 ≤ s₀ d := by unfold s₀; positivity
  linarith only [ht,hcost,hpos]

theorem low_field (s : ℝ) (hs : s ∈ Icc a b) (α : List κ)
    (hα : α.length < 7 * sob d) (z : Ω) :
    ‖mixed e α u (X s z)‖ ≤ I + 2 * (C * B.card * R) / c := by
  have hh := w.slab.low_iff.mp (w.closes s hs).2 α hα z
  rw [join_mixed e α w.slab.field w.slab.position] at hh
  exact (norm_fst_le _).trans hh

/-- At each point choose a norming functional for the mixed derivative.
The functional is held fixed while taking all the spatial derivatives. -/
theorem projected_embedding (s : ℝ) (hs : s ∈ Icc a b) (hD : 0 ≤ D₀)
    (hemb : ∀ g : D → ℝ, ContDiff ℝ ∞ g → ∀ z, ‖g (X s z)‖ ≤
      D₀ * ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β g (X s y)))
    (α : List κ) (z : Ω) :
    ‖mixed e α u (X s z)‖ ≤
      D₀ * ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β (mixed e α u) (X s y)) := by
  let v := mixed e α u
  have hv : ContDiff ℝ ∞ v := Composition.smooth e α w.slab.field
  obtain ⟨p,hp,he⟩ := exists_dual_vector'' ℝ (v (X s z))
  change p (v (X s z)) = ‖v (X s z)‖ at he
  have hb := hemb (p ∘ v) (p.contDiff.comp hv) z
  rw [Function.comp_apply, he, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hD)
  intro β _
  have hx : Continuous (X s) := (w.slab.energy s hs (w.boot s hs)).chart ()
  refine size_le m continuous_const (fun _ => zero_le_one)
    ((Composition.smooth e β (p.contDiff.comp hv)).continuous.comp hx)
    ((Composition.smooth e β hv).continuous.comp hx) ?_
  intro y
  rw [Composition.mixed_projection e β hv p]
  exact (p.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hp)

/-- The interval is the index set of one family so that later constants
can be chosen uniformly over all its slices. -/
def family : Family (Icc a b) Ω where
  μ i := μ i
  J i := J i
  F i := stripSize m μ J d N e t X u f i
  pos i := w.slab.pos i i.property
  small i := (w.slab.one i i.property (w.boot i i.property)).small ()
  cont i := (w.slab.one i i.property (w.boot i i.property)).cont ()
  lo i := w.slab.lower i i.property
  hi i := w.slab.upper i i.property
  nonneg _ := stripSize_nonneg _ _ _ _ _ _ _ _ _ _ _
  boot i := w.boot i i.property

end Closed

variable (w : OnStrip Λ Ξ m μ J d N e t X (q - r) f B C a b c I radius R)
include w

theorem closed_slice (s : ℝ) (hs : s ∈ Icc a b) (hd : 2 ≤ d)
    (hK : Convex ℝ K) (hr : ContDiff ℝ ∞ r)
    (here : ∀ z, q (X s z) ∈ K) (there : ∀ z, r (X s z) ∈ K)
    (bg : ∀ α : List κ, α.length ≤ N → ∀ z, ‖mixed e α r (X s z)‖ ≤ C₀)
    (hD : 0 ≤ D₀)
    (emb : ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β (mixed e α (q-r)) (X s y)))
    (hJ : ∀ z, (q (X s z)).2.1.1 = J s z) :
    Setup m (w.slab.one s hs (w.boot s hs)) d N e t (fun _ => X s)
      (fun _ => q) (fun _ => r) (fun _ => f) K B (I + 2 * (C * B.card * R) / c) C₀ D₀ := by
  have hq : ContDiff ℝ ∞ ((q-r) + r) := w.slab.field.add hr
  rw [sub_add_cancel] at hq
  exact ⟨hd,w.top_order s hs,hK,fun _ => hq,fun _ => hr,fun _ => here,fun _ => there,
    fun α hα _ => bg α hα,w.slab.energy s hs (w.boot s hs),
    fun α hα _ => w.low_field s hs α hα,
    ⟨hD,w.slab.spatial,w.slab.order,fun α hα _ => emb α hα⟩,fun _ => hJ⟩

/-- One Setup for the whole closed interval. The only additional
embedding input here is the scalar inequality on each spatial slice. -/
theorem closed_family (hab : a ≤ b) (hd : 2 ≤ d) (hK : Convex ℝ K)
    (hr : ContDiff ℝ ∞ r)
    (here : ∀ s ∈ Icc a b, ∀ z, q (X s z) ∈ K) (there : ∀ s ∈ Icc a b, ∀ z, r (X s z) ∈ K)
    (bg : ∀ α : List κ, α.length ≤ N → ∀ s ∈ Icc a b, ∀ z, ‖mixed e α r (X s z)‖ ≤ C₀)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc a b, ∀ g : D → ℝ, ContDiff ℝ ∞ g → ∀ z, ‖g (X s z)‖ ≤
      D₀ * ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β g (X s y)))
    (hJ : ∀ s ∈ Icc a b, ∀ z, (q (X s z)).2.1.1 = J s z) :
    Setup m w.family d N e t (fun s => X s) (fun _ => q) (fun _ => r) (fun _ => f)
      K B (I + 2 * (C * B.card * R) / c) C₀ D₀ := by
  have H (s : Icc a b) := w.closed_slice s s.property hd hK hr (here s s.property)
    (there s s.property) (fun α hα => bg α hα s s.property) hD
    (fun α _ => w.projected_embedding s s.property hD (emb s s.property) α)
    (hJ s s.property)
  refine ⟨hd,w.top_order a ⟨le_rfl,hab⟩,hK,fun s => (H s).field (),fun _ => hr,
    fun s => here s s.property, fun s => there s s.property,fun α hα s => bg α hα s s.property,
    ?_,fun α hα s => (H s).low α hα (),
    ⟨hD,w.slab.spatial,w.slab.order,fun α hα s => (H s).embedding.embedding α hα ()⟩,
    fun s => hJ s s.property⟩
  exact ⟨fun s => (H s).energy.chart (),fun _ => w.slab.field,fun _ => w.slab.position,
    fun s => (H s).energy.identity ()⟩

end
end Cusp.StripNorm.OnStrip
