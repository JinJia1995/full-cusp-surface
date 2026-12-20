import GraphInterval
import SpacingLimit

/-!
# Spacing on a half-open interval

For each pair of times we use the graph ending at the later time.
Only its spacing must agree with J. The smooth extensions on different
closed intervals need not agree outside the intervals.
-/
namespace Cusp.StripNorm
open Set Strip Frame Chain

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [CompactSpace Ω] [Nonempty Ω]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {X : ℝ → Ω → D}
  {r : D → Q ι E} {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E}
  {U₀ : E} {period : ι → D} {t₀ Tmax T c : ℝ} {J : ℝ → Ω → ℝ}

theorem graph_path (hX : Continuous (Function.uncurry X))
    (velocity : ∀ s ∈ Icc t₀ Tmax, ∀ z, HasDerivAt (fun τ => X τ z) (e t) s)
    (hT : t₀ < T) (hc : 0 < c)
    (prefixes : ∀ v ∈ Ico t₀ T, ∃ g : GraphInterval e t a y b S X r l A U₀ period t₀ Tmax,
      g.stop = v ∧ (∀ s ∈ Icc t₀ v, graphJ g.q X s = J s) ∧
      ∀ s ∈ Icc t₀ v, ∀ z, c ≤ -graphRate e t g.q X s z ∧
        -graphRate e t g.q X s z ≤ (1+1/20)*c) :
    SpacingPath J (leastSpacing J) t₀ T c := by
  have facts (v : ℝ) (hv : v ∈ Ico t₀ T) :
      Continuous (J v) ∧ (∀ z, 0 < J v z) ∧ IsLeast (range (J v)) (leastSpacing J v) ∧
      ∀ u ∈ Icc t₀ v, ∀ z,
        J v z + c * (v-u) ≤ J u z ∧ J u z ≤ J v z + ((1+1/20)*c) * (v-u) := by
    obtain ⟨g,stop,agree,rate⟩ := prefixes v hv
    have htime : v ∈ Icc t₀ Tmax := stop ▸ g.time
    have slab := graph_motion (g.initial (Classical.arbitrary Ω)).graph hX velocity
    unfold leastSpacing
    rw [← agree v ⟨hv.1,le_rfl⟩]
    refine ⟨slab.joint.comp (continuous_const.prodMk continuous_id),
      fun z => (g.eqn v ⟨hv.1,stop.ge⟩ z).positive,slab.least v htime,?_⟩
    intro u hu z
    rw [← agree u hu]
    rcases hu.2.eq_or_lt with he | hlt
    · simp [he]
    have compression : Formation.Compression (graphJ g.q X) u v c ((1+1/20)*c) := by
      refine ⟨hlt,hc,by linarith only [hc],?_,?_⟩
      · intro x
        exact (slab.joint.comp (continuous_id.prodMk (continuous_const (y := x)))).continuousOn
      · intro x s hs
        have hs' : s ∈ Ico t₀ Tmax := ⟨hu.1.trans hs.1,hs.2.trans_le htime.2⟩
        exact ⟨_,(slab.deriv s hs' x).hasDerivWithinAt,rate s ⟨hs'.1,hs.2.le⟩ x⟩
    exact Formation.spacing_at compression z
  exact ⟨hT,hc,fun v hv => (facts v hv).1,fun v hv => (facts v hv).2.1,
    fun v hv => (facts v hv).2.2.1,fun v hv => (facts v hv).2.2.2⟩

end Cusp.StripNorm
