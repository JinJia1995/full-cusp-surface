import JetLimit

/-!
# Local limits from uniform Cauchy estimates

Completeness gives the pointwise limits of both the fields and their first
derivatives. The same Cauchy estimates then give uniform convergence on the
original sets. At positive times we shrink the set once to ensure smoothness.
-/
namespace Cusp.StripNorm
open Set Filter
open scoped ContDiff Topology

variable {D : Type*} {E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {θ : D →L[ℝ] ℝ} {W : ℕ → D → E} {x : D}

omit [NormedSpace ℝ E] in
theorem values_from_cauchy
    (h : ∃ s ∈ 𝓝 x, UniformCauchySeqOn W atTop (s ∩ {y | 0 ≤ θ y})) :
    LocalValues θ W x := by
  obtain ⟨s,hs,seq⟩ := h
  refine ⟨s,hs,limitField W,seq.tendstoUniformlyOn_of_tendsto ?_⟩
  exact fun _ hy => (seq.cauchySeq hy).tendsto_limUnder

theorem jets_from_cauchy
    (sm : ∃ t ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ y ∈ t, ContDiffAt ℝ ∞ (W i) y)
    (h : ∃ s ∈ 𝓝 x, UniformCauchySeqOn W atTop s ∧
      UniformCauchySeqOn (fun i => fderiv ℝ (W i)) atTop s) :
    LocalJets W x := by
  obtain ⟨t,ht,smooth⟩ := sm
  obtain ⟨s,hs,seq,dseq⟩ := h
  obtain ⟨u,sub,op,hx⟩ := mem_nhds_iff.mp (inter_mem hs ht)
  refine ⟨u,op,hx,?_,limitField W,limitField (fun i => fderiv ℝ (W i)),?_,?_⟩
  · filter_upwards [smooth] with i hi
    exact fun y hy => hi y (sub hy).2
  · exact (seq.tendstoUniformlyOn_of_tendsto
      (f := limitField W) (fun _ hy => (seq.cauchySeq hy).tendsto_limUnder)).mono
        (fun _ hy => (sub hy).1)
  · exact (dseq.tendstoUniformlyOn_of_tendsto
      (f := limitField (fun i => fderiv ℝ (W i)))
      (fun _ hy => (dseq.cauchySeq hy).tendsto_limUnder)).mono (fun _ hy => (sub hy).1)

omit [CompleteSpace E] in
theorem LocalJets.values (h : LocalJets W x) (θ : D →L[ℝ] ℝ) : LocalValues θ W x := by
  obtain ⟨s,op,hx,_,V,_,conv,_⟩ := h
  exact ⟨s,op.mem_nhds hx,V,conv.mono inter_subset_left⟩

end Cusp.StripNorm
