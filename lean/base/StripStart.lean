import StripClosure
import EntryCollar

/-!
# Starting the bootstrap from unweighted data

We estimate the two initial quantities before constructing a family
of slices. The fixed positive lower bound for the entrance spacing
is used only for the highest slope. The pointwise estimate uses the
ordinary derivative squares directly.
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
variable {j ε : ℝ}

def ordinaryTerm (e : κ → D) (X : ℝ → Ω → D) (u : D → Q ι E) (f : D → ℝ)
    (s : ℝ) (α : List κ) (z : Ω) : ℝ :=
  base (mixed e α u (X s z)) (mixed e α f (X s z)) + state (mixed e α u (X s z))

def ordinary (m : Measure Ω) (N : ℕ) (e : κ → D) (X : ℝ → Ω → D)
    (u : D → Q ι E) (f : D → ℝ) (s : ℝ) :=
  ∑ α ∈ words κ N, ∫ z, ordinaryTerm e X u f s α z ∂m

namespace Slab
variable (h : Slab m μ J d N e t X u f B C a b)
include h

omit [DecidableEq κ] [Fintype κ] [BorelSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  [IsFiniteMeasure m] in
theorem ordinary_cont (s : ℝ) (α : List κ) : Continuous (ordinaryTerm e X u f s α) := by
  have hc : Continuous (X s) := h.chart.comp (continuous_const.prodMk continuous_id)
  have hu := (Composition.smooth e α h.field).continuous.comp hc
  have hf := (Composition.smooth e α h.position).continuous.comp hc
  exact ((((hu.fst.norm.pow 2).add (hf.pow 2)).add (hu.snd.fst.fst.pow 2)).add
    (array_cont hu.snd.fst.snd)).add
    ((hu.snd.snd.fst.norm.pow 2).add (array_cont hu.snd.snd.snd))

theorem norm_from_entry (hab : a ≤ b) (hj : 0 < j) (hl : ∀ z, j ≤ J a z) :
    stripSize m μ J d N e t X u f a ^ 2 ≤ (1 + 1/j) * ordinary m N e X u f a := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have h1 : μ a ≤ 1 := (h.lower a ha (Classical.arbitrary Ω)).trans (h.upper a ha _)
  have hc : Continuous (X a) := h.chart.comp (continuous_const.prodMk continuous_id)
  have cJ : Continuous (J a) := h.spacing.comp (continuous_const.prodMk continuous_id)
  rw [stripSize_sq _ _ _ _ _ _ _ _ _ _ _ (h.jpos a ha), ordinary, Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hd := density_cont ((Composition.smooth e α h.field).continuous.comp hc)
    ((Composition.smooth e α h.position).continuous.comp hc) cJ
    (fun z => (h.jpos a ha z).ne') α.length N
  have hw : ρ (μ a) (s₀ d) α.length (α.count t) ≤ 1 :=
    Real.rpow_le_one (h.pos a ha).le h1 (b_nonneg _ _ _)
  have hw2 : ρ (μ a) (s₀ d) α.length (α.count t) ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (Real.rpow_pos_of_pos (h.pos a ha) _).le hw 2).trans_eq (one_pow 2)
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((Cusp.Spatial.integrable_slice m hd).const_mul _)
    ((Cusp.Spatial.integrable_slice m (h.ordinary_cont a α)).const_mul _) ?_
  intro z
  exact (mul_le_of_le_one_left ((base_nonneg _ _).trans
    (base_le _ _ (h.jpos a ha z).le)) hw2).trans (density_plain _ _ hj (hl z) (h.upper a ha z))

theorem low_from_entry (hab : a ≤ b) (he : 0 ≤ ε) (hi : ordinary m N e X u f a ≤ ε^2) :
    envelope d e (join u f) X a ≤ C * B.card * ε := by
  have ha : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hc : Continuous (X a) := h.chart.comp (continuous_const.prodMk continuous_id)
  apply h.low_iff.mpr
  intro γ hγ z
  have hn := h.room
  refine (h.embedding a ha γ (by omega) z).trans ?_
  have hb (β : List κ) (hβ : β ∈ B) :
      Exchange.size m 1 (fun z => mixed e β (mixed e γ (join u f)) (X a z)) ≤ ε := by
    have hl : γ ++ β ∈ words κ N := by
      rw [mem_words, List.length_append]
      have := h.order β hβ
      omega
    have hw : (∫ z, ordinaryTerm e X u f a (γ ++ β) z ∂m) ≤ ordinary m N e X u f a :=
      Finset.single_le_sum (f := fun α => ∫ z, ordinaryTerm e X u f a α z ∂m)
        (fun _ _ => integral_nonneg (fun _ => add_nonneg (base_nonneg _ _) (state_nonneg _))) hl
    rw [← Embedding.mixed_append]
    apply (Real.sqrt_le_iff.mpr ⟨he,?_⟩)
    have hu := ((Composition.smooth e (γ ++ β) (join_smooth h.field h.position)).continuous.comp hc)
    refine le_trans ?_ (hw.trans hi)
    simp only [Pi.one_apply, one_mul]
    refine integral_mono (Cusp.Spatial.integrable_slice m (hu.norm.pow 2))
      (Cusp.Spatial.integrable_slice m (h.ordinary_cont a _)) ?_
    intro z
    simp only [Function.comp_apply, join_mixed e _ h.field h.position]
    unfold ordinaryTerm
    simpa only [density, one_mul, zero_ne_one, if_false, add_zero] using
      (joint_sq (N := 1) (n := 0) (mixed e (γ ++ β) u (X a z))
        (mixed e (γ ++ β) f (X a z)) zero_le_one le_rfl)
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs h.constant

/-- Only the prefix energy balances and the original smallness
conditions remain to be supplied after the entrance estimate. -/
theorem start {Λ Ξ : Type*} (hab : a ≤ b) (hj : 0 < j) (hl : ∀ z, j ≤ J a z)
    (he : 0 ≤ ε) (hi : ordinary m N e X u f a ≤ ε^2)
    (he1 : (1+1/j) * ε^2 < 1) (hR : 0 ≤ R) (hr : R ≤ 1/2)
    (hc : 0 < c) (h0 : 0 < r)
    (hL : C * B.card * ε + 2 * (C * B.card * R) / c ≤ r / 2)
    (supply : ∀ v ∈ Icc a b, (∀ s ∈ Icc a v,
        stripSize m μ J d N e t X u f s ≤ 1 ∧ envelope d e (join u f) X s ≤ r) →
      ∃ g : Regular.Segment m Λ Ξ (stripSize m μ J d N e t X u f) μ a v c R,
        g.d = d ∧ g.N = (N : ℝ) ∧ ∀ s ∈ Icc a v, g.J s = J s) :
    OnStrip Λ Ξ m μ J d N e t X u f B C a b c (C * B.card * ε) r R := by
  refine ⟨h,hR,hr,hc,h0,hL,?_,h.low_from_entry hab he hi,supply⟩
  have hF := (h.norm_from_entry hab hj hl).trans_lt
    ((mul_le_mul_of_nonneg_left hi (show 0 ≤ 1+1/j by positivity)).trans_lt he1)
  nlinarith only [hF]

end Slab
end
end Cusp.StripNorm
