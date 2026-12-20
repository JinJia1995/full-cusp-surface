import TraceLimit

/-!
# The endpoint spacing

The spacing J is prescribed only on [a,T). On each shorter interval
the fields and the smooth extensions can be different. The estimates
at fixed labels pass to a uniform limit. Compactness then identifies
the failure of a uniform positive lower bound with a zero of the limit.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
open Set

variable {κ D Ω : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {d N : ℕ}
  {e : κ → D} {t : κ} {X : ℝ → Ω → D} {u : D → Q ι E} {f : D → ℝ}
  {B : Finset (List κ)} {C a b c I r R : ℝ}
open Filter

namespace OnStrip
variable {Λ Ξ : Type*}

theorem segment (w : OnStrip Λ Ξ m μ J d N e t X u f B C a b c I r R) (hab : a ≤ b) :
    ∃ g : Regular.Segment m Λ Ξ (stripSize m μ J d N e t X u f) μ a b c R,
      g.d = d ∧ g.N = (N : ℝ) ∧ ∀ s ∈ Icc a b, g.J s = J s :=
  w.supply b ⟨hab,le_rfl⟩ (fun s hs => ⟨(w.closes s hs).1.trans (w.small.trans (by norm_num)),
    (w.closes s hs).2.trans (w.threshold.trans (half_le_self w.radius.le))⟩)

/-- Work with the smooth spacing supplied by the regular interval.
Transfer only the two endpoint values to the actual spacing. -/
theorem compression (w : OnStrip Λ Ξ m μ J d N e t X u f B C a b c I r R)
    {ℓ v : ℝ} (hv : v ∈ Icc a b) (hℓ : ℓ ∈ Icc a v) (z : Ω) :
    J v z + c * (v-ℓ) ≤ J ℓ z ∧ J ℓ z ≤ J v z + ((1+1/20)*c) * (v-ℓ) := by
  rcases hℓ.2.eq_or_lt with he|hlt
  · simp [he]
  obtain ⟨g,_,_,hj⟩ := w.segment (hv.1.trans hv.2)
  have ha : Formation.Compression g.J ℓ v c ((1+1/20)*c) := by
    refine ⟨hlt,g.hc,by linarith only [g.hc],?_,?_⟩
    · intro x
      exact (g.slab.joint.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
    · intro x s hs
      have hs' : s ∈ Ico a b := ⟨hℓ.1.trans hs.1,hs.2.trans_le hv.2⟩
      exact ⟨_, (g.slab.deriv s hs' x).hasDerivWithinAt, by linarith only [g.fall s hs' x],
        g.ratio s hs' x⟩
  rw [← hj v hv, ← hj ℓ ⟨hℓ.1,hℓ.2.trans hv.2⟩]
  exact Formation.spacing_at ha z

end OnStrip

variable {T : ℝ}

/-- These data require no choice of a minimizing label as a function of time. -/
structure SpacingPath (J : ℝ → Ω → ℝ) (μ : ℝ → ℝ) (a T c : ℝ) : Prop where
  before : a < T
  speed : 0 < c
  space : ∀ s ∈ Ico a T, Continuous (J s)
  pos : ∀ s ∈ Ico a T, ∀ z, 0 < J s z
  minimum : ∀ s ∈ Ico a T, IsLeast (Set.range (J s)) (μ s)
  squeeze : ∀ v ∈ Ico a T, ∀ ℓ ∈ Icc a v, ∀ z,
    J v z + c * (v-ℓ) ≤ J ℓ z ∧ J ℓ z ≤ J v z + ((1+1/20)*c) * (v-ℓ)

theorem OnStrip.path {Λ Ξ : Type*} (hT : a < T)
    (prefixes : ∀ b ∈ Ioo a T, ∃ (J' : ℝ → Ω → ℝ) (X : ℝ → Ω → D)
        (u : D → Q ι E) (f : D → ℝ), OnStrip Λ Ξ m μ J' d N e t X u f B C a b c I r R ∧
      ∀ s ∈ Icc a b, J' s = J s) : SpacingPath J μ a T c := by
  have localFacts (v : ℝ) (hv : v ∈ Ico a T) :
      0 < c ∧ Continuous (J v) ∧ (∀ z, 0 < J v z) ∧ IsLeast (Set.range (J v)) (μ v) ∧
      ∀ ℓ ∈ Icc a v, ∀ z,
        J v z + c * (v-ℓ) ≤ J ℓ z ∧ J ℓ z ≤ J v z + ((1+1/20)*c) * (v-ℓ) := by
    obtain ⟨b,hvb,hb⟩ := exists_between hv.2
    have h : v ∈ Icc a b := ⟨hv.1,hvb.le⟩
    obtain ⟨J',X,u,f,w,he⟩ := prefixes b ⟨hv.1.trans_lt hvb,hb⟩
    obtain ⟨g,_,_,hj⟩ := w.segment (hv.1.trans hvb.le)
    rw [← he v h]
    refine ⟨w.speed,w.slab.spacing.comp (continuous_const.prodMk continuous_id),
      w.slab.jpos v h,?_,?_⟩
    · rw [← hj v h]
      exact g.slab.least v h
    · intro ℓ hℓ z
      rw [← he ℓ ⟨hℓ.1,hℓ.2.trans hvb.le⟩]
      exact w.compression h hℓ z
  exact ⟨hT,(localFacts a ⟨le_rfl,hT⟩).1,fun v hv => (localFacts v hv).2.1,
    fun v hv => (localFacts v hv).2.2.1,fun v hv => (localFacts v hv).2.2.2.1,
    fun v hv => (localFacts v hv).2.2.2.2⟩

namespace SpacingPath
variable (p : SpacingPath J μ a T c)
include p

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [Nonempty Ω] in
theorem limit :
    ∃ G : Ω → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∀ s ∈ Ico a T, ∀ z,
        G z + c * (T-s) ≤ J s z ∧ J s z ≤ G z + ((1+1/20)*c) * (T-s) := by
  let L := (1+1/20)*c
  have hm (v : ℝ) (hv : v ∈ Ico a T) (s : ℝ) (hs : s ∈ Icc a v) (z : Ω) :
      ‖J v z - J s z‖ ≤ L * (v-s) := by
    obtain ⟨hl,hu⟩ := p.squeeze v hv s hs z
    have hj := (le_add_of_nonneg_right (mul_nonneg p.speed.le (sub_nonneg.mpr hs.2))).trans hl
    rw [Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hj)]
    unfold L
    linarith only [hu]
  obtain ⟨G,hG,_⟩ := uniform_trace (ω := fun x => L * x) p.before
    (continuous_const.mul continuous_id) (mul_zero _) hm
  refine ⟨G,hG.continuous ?_,hG,?_,?_⟩
  · filter_upwards [Ico_mem_nhdsLT p.before] with s hs using p.space s hs
  · intro z
    apply ge_of_tendsto (hG.tendsto_at z)
    filter_upwards [Ico_mem_nhdsLT p.before] with s hs using (p.pos s hs z).le
  · intro s hs z
    have ht : Tendsto (fun v => v-s) (𝓝[<] T) (𝓝 (T-s)) :=
      (continuous_id.sub continuous_const).continuousAt.continuousWithinAt
    constructor
    · apply le_of_tendsto ((hG.tendsto_at z).add (ht.const_mul c))
      filter_upwards [Ioo_mem_nhdsLT hs.2] with v hv
      exact (p.squeeze v ⟨hs.1.trans hv.1.le,hv.2⟩ s ⟨hs.1,hv.1.le⟩ z).1
    · apply ge_of_tendsto ((hG.tendsto_at z).add (ht.const_mul L))
      filter_upwards [Ioo_mem_nhdsLT hs.2] with v hv
      exact (p.squeeze v ⟨hs.1.trans hv.1.le,hv.2⟩ s ⟨hs.1,hv.1.le⟩ z).2

omit [MeasurableSpace Ω] [BorelSpace Ω] in
/-- Excluding a positive lower bound is the continuation input.
The conclusion includes a fixed terminal label for all the upper bounds. -/
theorem contact (hgap : ¬ ∃ j : ℝ, 0 < j ∧ ∀ s ∈ Ico a T, j ≤ μ s) :
    ∃ G : Ω → ℝ, Continuous G ∧ TendstoUniformly J G (𝓝[<] T) ∧ (∀ z, 0 ≤ G z) ∧
      ∃ z, G z = 0 ∧ ∀ s ∈ Ico a T,
        c * (T-s) ≤ μ s ∧ μ s ≤ J s z ∧ J s z ≤ ((1+1/20)*c) * (T-s) := by
  obtain ⟨G,hc,ht,hp,hb⟩ := p.limit
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hc.continuousOn
  have hm (s : ℝ) (hs : s ∈ Ico a T) : G z + c * (T-s) ≤ μ s := by
    obtain ⟨x,hx⟩ := (p.minimum s hs).1
    rw [← hx]
    exact (add_le_add (hz (mem_univ x)) le_rfl).trans (hb s hs x).1
  have h0 : G z = 0 := by
    apply le_antisymm _ (hp z)
    by_contra! hl
    exact hgap ⟨G z,hl,fun s hs => (le_add_of_nonneg_right
      (mul_pos p.speed (sub_pos.mpr hs.2)).le).trans (hm s hs)⟩
  refine ⟨G,hc,ht,hp,z,h0,fun s hs => ⟨?_,(p.minimum s hs).2 ⟨z,rfl⟩,?_⟩⟩
  · simpa only [h0,zero_add] using hm s hs
  · simpa only [h0,zero_add] using (hb s hs z).2

end SpacingPath
end
end Cusp.StripNorm
