import StripClosure
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Uniform limits of low derivatives at the terminal time

The modulus is imposed only before the terminal time. Completeness
gives a limit at each label. Passing to this limit in the same modulus
gives both a quantitative error bound and uniform convergence. For a
graph derivative, smooth extensions may vary with the closed interval
on which the estimate is proved.
-/
namespace Cusp.StripNorm
open Set Filter MeasureTheory Weights Chain Frame
open scoped Topology
noncomputable section

variable {Ω : Type*} {a T : ℝ}

/-- A common time modulus on the half-open interval gives a uniform
left limit. No topology is required on the set of labels. -/
theorem uniform_trace {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]
    {F : ℝ → Ω → V} {ω : ℝ → ℝ} (hT : a < T) (hw : Continuous ω) (hz : ω 0 = 0)
    (hm : ∀ v ∈ Ico a T, ∀ u ∈ Icc a v, ∀ z, ‖F v z - F u z‖ ≤ ω (v-u)) :
    ∃ g : Ω → V, TendstoUniformly F g (𝓝[<] T) ∧
      ∀ u ∈ Ico a T, ∀ z, ‖g z - F u z‖ ≤ ω (T-u) := by
  have point (z : Ω) : ∃ y, Tendsto (fun v => F v z) (𝓝[<] T) (𝓝 y) := by
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    obtain ⟨δ,hδ,hsmall⟩ := Metric.continuousAt_iff.mp (hw.continuousAt (x := 0)) ε hε
    let S := Ioo (max a (T-δ)) T
    have hs : S ∈ 𝓝[<] T := Ioo_mem_nhdsLT (max_lt hT (sub_lt_self T hδ))
    have step (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) :
        dist (F v z) (F u z) < ε := by
      have ha := (max_lt_iff.mp hu.1).1
      have hb := (max_lt_iff.mp hu.1).2
      have hdist : dist (v-u) (0 : ℝ) < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sub_nonneg.mpr huv)]
        linarith only [hb,hv.2]
      have hl := hsmall hdist
      rw [Real.dist_eq, hz, sub_zero] at hl
      rw [dist_eq_norm]
      exact (hm v ⟨ha.le.trans huv,hv.2⟩ u ⟨ha.le,huv⟩ z).trans_lt
        ((le_abs_self _).trans_lt hl)
    refine ⟨(fun t => F t z) '' S, image_mem_map hs, ?_⟩
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rcases le_total u v with huv | hvu
    · rw [dist_comm]
      exact step u v hu hv huv
    · exact step v u hv hu hvu
  choose g hg using point
  have bound (u : ℝ) (hu : u ∈ Ico a T) (z : Ω) : ‖g z - F u z‖ ≤ ω (T-u) := by
    have ht : Tendsto (fun v => ω (v-u)) (𝓝[<] T) (𝓝 (ω (T-u))) :=
      (hw.comp (continuous_id.sub continuous_const)).continuousAt.continuousWithinAt
    refine le_of_tendsto_of_tendsto ((hg z).sub (tendsto_const_nhds (x := F u z))).norm ht ?_
    filter_upwards [Ioo_mem_nhdsLT hu.2] with v hv
    exact hm v ⟨hu.1.trans hv.1.le,hv.2⟩ u ⟨hu.1,hv.1.le⟩ z
  refine ⟨g, Metric.tendstoUniformly_iff.mpr ?_, bound⟩
  intro ε hε
  have ht : Tendsto (fun u => ω (T-u)) (𝓝[<] T) (𝓝 (ω (T-T))) :=
    (hw.comp (continuous_const.sub continuous_id)).continuousAt.continuousWithinAt
  rw [sub_self, hz] at ht
  filter_upwards [Ico_mem_nhdsLT hT, ht.eventually (gt_mem_nhds hε)] with u hu hω
  intro z
  rw [dist_eq_norm]
  exact (bound u hu z).trans_lt hω

variable {ι E κ D Λ Ξ : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {d N : ℕ} {e : κ → D} {t : κ}
  {B : Finset (List κ)} {C c I r R : ℝ}

/-- The fixed function F records the chosen derivative on actual slices.
Only its values on each regular prefix must come from a smooth graph.
In particular, no condition is imposed on F at T. -/
theorem OnStrip.trace {F : ℝ → Ω → Q ι E × ℝ} (hT : a < T)
    (γ : List κ) (hγ : γ.length < 7 * sob d)
    (prefixes : ∀ b ∈ Ioo a T, ∃ (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ) (X : ℝ → Ω → D)
        (u : D → Q ι E) (f : D → ℝ), OnStrip Λ Ξ m μ J d N e t X u f B C a b c I r R ∧
      ∀ s ∈ Icc a b, ∀ z, F s z = mixed e γ (join u f) (X s z)) :
    ∃ g : Ω → Q ι E × ℝ, Continuous g ∧ TendstoUniformly F g (𝓝[<] T) ∧
      ∀ s ∈ Ico a T, ∀ z, ‖g z - F s z‖ ≤
        (2 * (C * B.card * R) / c) * Real.sqrt (((1+1/20)*c) * (T-s)) := by
  let ω (h : ℝ) := (2 * (C * B.card * R) / c) * Real.sqrt (((1+1/20)*c) * h)
  have hw : Continuous ω :=
    continuous_const.mul (continuous_const.mul continuous_id).sqrt
  have hm (v : ℝ) (hv : v ∈ Ico a T) (s : ℝ) (hs : s ∈ Icc a v) (z : Ω) :
      ‖F v z - F s z‖ ≤ ω (v-s) := by
    obtain ⟨b,hvb,hb⟩ := exists_between hv.2
    obtain ⟨μ,J,X,u,f,w,he⟩ := prefixes b ⟨hv.1.trans_lt hvb,hb⟩
    rw [he v ⟨hv.1,hvb.le⟩ z, he s ⟨hs.1,hs.2.trans hvb.le⟩ z]
    exact w.modulus ⟨hv.1,hvb.le⟩ hs γ hγ z
  obtain ⟨g,hg,hbound⟩ := uniform_trace hT hw (by simp [ω]) hm
  refine ⟨g, hg.continuous ?_, hg, hbound⟩
  filter_upwards [Ioo_mem_nhdsLT hT] with b hb
  obtain ⟨μ,J,X,u,f,w,he⟩ := prefixes b hb
  have hx : Continuous (X b) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  rw [show F b = fun z => mixed e γ (join u f) (X b z) from funext (he b ⟨hb.1.le,le_rfl⟩)]
  exact (Composition.smooth e γ (join_smooth w.slab.field w.slab.position)).continuous.comp hx

end
end Cusp.StripNorm
