import MHDFourCusp.TerminalBounds

/-!
# Actual traces and regular-side jets on a half-open chart

The full state and all weak wave coefficients are taken from the
same physical ray. Uniform continuity follows from the mixed bounds
without a positive spacing lower bound.
-/

set_option autoImplicit false
set_option maxHeartbeats 510000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Interaction PlaneEquations
open Localization.Profile PlaneEndpoint Regional

variable {i : Family} {b E δ r ε T a g : ℝ} {K : Set State} {S : Set ℝ} {R : Set Point}
  {U : Field} {X : Scalar} {d : Localization.Profile}

theorem vertical_limit {E : Type*} [MetricSpace E] [CompleteSpace E]
    {L T a : ℝ} {f : Point → E} {I : Set ℝ} (ht : L < T) (ha : a ∈ I)
    (h : UniformContinuousOn f (Ico L T ×ˢ I)) :
    ∃ z, Tendsto (fun t => f (t,a)) (𝓝[<] T) (𝓝 z) := by
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε he
  obtain ⟨δ,hd,hu⟩ := Metric.uniformContinuousOn_iff.mp h ε he
  have hs : Tendsto (fun t => (t,a)) (𝓝[<] T) (𝓝 (T,a)) :=
    (show Tendsto id (𝓝[<] T) (𝓝 T) from nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have hi := inter_mem (Ioo_mem_nhdsLT ht) (Metric.tendsto_nhds.mp hs _ (half_pos hd))
  refine ⟨_,image_mem_map hi,?_⟩
  rintro _ ⟨s,⟨hs₁,hs₂⟩,rfl⟩ _ ⟨t,⟨ht₁,ht₂⟩,rfl⟩
  refine hu (s,a) ⟨Ioo_subset_Ico_self hs₁,ha⟩ (t,a) ⟨Ioo_subset_Ico_self ht₁,ha⟩ ?_
  exact (dist_triangle_right _ _ (T,a)).trans_lt
    ((add_lt_add hs₂ ht₂).trans_eq (add_halves _))

theorem terminal_trace (start : d.time ε - δ < T) (closed : IsClosed K)
    (admissible : K ⊆ oblique)
    (states : ∀ q ∈ d.strip δ r ε T, pulled U X q ∈ K)
    (h : TerminalBounds i U X (d.strip δ r ε T))
    (ha : a ∈ Ioo (d.a₀-r) (d.a₀+r)) :
    ∃ z ∈ oblique, ∃ w : Family → ℝ,
      Tendsto (fun t => pulled U X (t,a)) (𝓝[<] T) (𝓝 z) ∧
      (∀ j, Tendsto (fun t => weak i U X j (t,a)) (𝓝[<] T) (𝓝 (w j))) ∧
      Tendsto (fun t => G i U X t a) (𝓝[<] T) (𝓝 (genuine i z)) ∧
      Tendsto (fun t => A i U X t a) (𝓝[<] T)
        (𝓝 (∑ j, speedDerivative i z j * w j)) := by
  have ha' := Ioo_subset_Icc_self ha
  obtain ⟨z,hz⟩ := vertical_limit start ha' h.state_uniform
  have hw (j) := vertical_limit start ha' (h.weak_uniform j)
  choose w hw using hw
  have hd : z ∈ oblique := by
    apply admissible
    refine closed.mem_of_tendsto hz ?_
    filter_upwards [Ioo_mem_nhdsLT start] with t ht
    exact states (t,a) ⟨Ioo_subset_Ico_self ht,ha'⟩
  refine ⟨z,hd,w,hz,hw,(speedDerivative_smooth i i hd).continuousAt.tendsto.comp hz,?_⟩
  exact tendsto_finset_sum Finset.univ fun j _ =>
    ((speedDerivative_smooth i j hd).continuousAt.tendsto.comp hz).mul (hw j)

theorem open_terminal (ht : T ∈ Ioc (d.time ε - δ) (d.time ε + δ))
    (times : ∀ q ∈ R, q.1 ∈ Ico (d.time ε - δ) T)
    (labels : ∀ q ∈ R, q.2 ∈ S)
    (common : d.strip δ r ε T ⊆ R)
    (sol : ∀ q ∈ R, SolutionAt b U (graph X q))
    (ray : ∀ q ∈ R, CharacteristicAt i U X q)
    (positive : ∀ q ∈ R, 0 < spacing X q)
    (last : ∀ m > (0:ℝ), (∀ q ∈ R, m ≤ spacing X q) → d.time ε + δ ≤ T)
    (accuracy : ∀ q ∈ R, d.Spacing E ε q.1 q.2 (spacing X q) ∧
      d.First E ε q.1 q.2 (deriv (J X q.1) q.2) ∧
      d.Second E ε q.1 q.2 (deriv (deriv (J X q.1)) q.2) ∧
      d.TimeRate E ε q.2 (fderiv ℝ (spacing X) q (1,0)) ∧
      d.Position E ε q.1 q.2 (X q) ∧
      d.Wave g E ε q.2 (amplitude i U X q))
    (closed : IsClosed K) (admissible : K ⊆ oblique)
    (states : ∀ q ∈ d.strip δ r ε T, pulled U X q ∈ K)
    (h : TerminalBounds i U X (d.strip δ r ε T)) :
    d.OpenRegion S E δ r g ε T R
      (J X) (Function.curry X) (V i U X) (G i U X) (A i U X) := by
  have trace := fun x => terminal_trace (a := x) ht.1 closed admissible states h
  refine ⟨ht.1,ht.2,times,labels,common,positive,fun q hq => (accuracy q hq).1,
    fun q hq => (accuracy q hq).2.2.2.2.1,last,?_,h.Jbound,h.firstBound,h.secondBound,
    h.Xbound,h.vbound,?_,?_,?_⟩
  · intro t htt x hx
    have hp := common (show (t,x) ∈ d.strip δ r ε T from
      ⟨Ioo_subset_Ico_self htt,Ioo_subset_Icc_self hx⟩)
    have hc := ray _ hp
    have hj : HasDerivAt (fun s => J X s x) (fderiv ℝ (spacing X) (t,x) (1,0)) t :=
      (spacing_differentiable hc.smooth).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    obtain ⟨_,h₁,h₂,h₃,_,hv⟩ := accuracy _ hp
    refine ⟨h₁,h₂,?_,hv,?_⟩
    · rw [hj.deriv]
      exact h₃
    · rw [hc.spacing_eq (sol _ hp)] at hj
      exact hj
  · intro t htt x hx
    have hc := ray (t,x) (common ⟨Ioo_subset_Ico_self htt,Ioo_subset_Icc_self hx⟩)
    exact hc.diff.hasFDerivAt.comp_hasDerivAt x
      ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  · intro x hx
    obtain ⟨_,_,_,_,_,hg,_⟩ := trace x hx
    exact hg.cauchy_map
  · intro x hx
    obtain ⟨_,_,_,_,_,_,ha⟩ := trace x hx
    exact ha.cauchy_map

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.open_terminal
