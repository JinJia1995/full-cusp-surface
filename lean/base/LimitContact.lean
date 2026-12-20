import FiniteCusp

/-!
# Simultaneous limits of contact times, labels and paths

We record the time, the label and the path values at rational times
in one compact space. For a sample beyond a path's lifespan we use
its initial value. Each rational time strictly below the limiting
lifespan eventually lies in the actual interval. At every real time
in that interval the common Lipschitz estimate makes the selected
sequence Cauchy by comparison with one nearby rational sample.
-/
namespace Cusp.StripNorm
open Set Filter
open scoped Topology

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [FirstCountableTopology Z]
  {s r δ B L : ℝ}

set_option maxHeartbeats 1500000 in
theorem limit_contact (Tᵢ : ℕ → ℝ) (zᵢ : ℕ → Z) (Xᵢ : ℕ → ℝ → ℝ)
    (hδ : 0 < δ) (times : ∀ i, Tᵢ i ∈ Icc (s+δ) r)
    (bounded : ∀ i, ∀ t ∈ Ico s (Tᵢ i), |Xᵢ i t| ≤ B)
    (lip : ∀ i, ∀ t ∈ Ico s (Tᵢ i), ∀ u ∈ Ico s (Tᵢ i),
      |Xᵢ i t-Xᵢ i u| ≤ L*|t-u|) :
    ∃ (φ : ℕ → ℕ) (T : ℝ) (z : Z) (X : ℝ → ℝ),
      StrictMono φ ∧ T ∈ Icc (s+δ) r ∧ Tendsto (Tᵢ ∘ φ) atTop (𝓝 T) ∧
      Tendsto (zᵢ ∘ φ) atTop (𝓝 z) ∧
      ∀ t ∈ Ico s T, Tendsto (fun i => Xᵢ (φ i) t) atTop (𝓝 (X t)) := by
  have start (i : ℕ) : s ∈ Ico s (Tᵢ i) :=
    ⟨le_rfl,(lt_add_of_pos_right s hδ).trans_le (times i).1⟩
  let sample (i : ℕ) (q : ℚ) : Icc (-B) B :=
    if h : (q : ℝ) ∈ Ico s (Tᵢ i) then ⟨Xᵢ i q,abs_le.mp (bounded i q h)⟩
    else ⟨Xᵢ i s,abs_le.mp (bounded i s (start i))⟩
  let data : ℕ → Icc (s+δ) r × Z × (ℚ → Icc (-B) B) :=
    fun i => (⟨Tᵢ i,times i⟩,zᵢ i,sample i)
  obtain ⟨⟨T,z,P⟩,φ,hφ,lim⟩ := CompactSpace.tendsto_subseq data
  have hT : Tendsto (Tᵢ ∘ φ) atTop (𝓝 (T : ℝ)) :=
    (continuous_subtype_val.tendsto T).comp lim.fst_nhds
  have samples (q : ℚ) (hq : (q : ℝ) ∈ Ico s (T : ℝ)) :
      Tendsto (fun i => Xᵢ (φ i) q) atTop (𝓝 (P q : ℝ)) := by
    have hq' : Tendsto (fun i => (sample (φ i) q : ℝ)) atTop (𝓝 (P q : ℝ)) :=
      (continuous_subtype_val.tendsto (P q)).comp (tendsto_pi_nhds.mp lim.snd_nhds.snd_nhds q)
    apply hq'.congr'
    filter_upwards [hT.eventually (lt_mem_nhds hq.2)] with i hi
    have valid : (q : ℝ) ∈ Ico s (Tᵢ (φ i)) := ⟨hq.1,hi⟩
    simp only [sample,dif_pos valid]
  have point (t : ℝ) (ht : t ∈ Ico s (T : ℝ)) :
      ∃ x : ℝ, Tendsto (fun i => Xᵢ (φ i) t) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hL : 0 < 1+|L| := by positivity
    have hd : 0 < ε/4/(1+|L|) := by positivity
    obtain ⟨q,htq,hq⟩ := exists_rat_btwn (lt_min ht.2 (lt_add_of_pos_right t hd))
    obtain ⟨hqT,near⟩ := lt_min_iff.mp hq
    have gap : L*|t-(q : ℝ)| < ε/4 := by
      rw [abs_of_neg (sub_neg.mpr htq),neg_sub,mul_comm L]
      have big : L ≤ 1+|L| := (le_abs_self L).trans (le_add_of_nonneg_left zero_le_one)
      exact (mul_le_mul_of_nonneg_left big (sub_nonneg.mpr htq.le)).trans_lt
        ((lt_div_iff₀ hL).mp (sub_lt_iff_lt_add'.mpr near))
    have close : ∀ᶠ i in atTop, dist (Xᵢ (φ i) t) (P q : ℝ) < ε/2 := by
      have atq := samples q ⟨ht.1.trans htq.le,hqT⟩
      filter_upwards [hT.eventually (lt_mem_nhds hqT),
        Metric.tendsto_nhds.mp atq (ε/4) (by positivity)] with i hi hi'
      have tq : (q : ℝ) < Tᵢ (φ i) := hi
      have step : dist (Xᵢ (φ i) t) (Xᵢ (φ i) q) < ε/4 := by
        rw [Real.dist_eq]
        exact (lip (φ i) t ⟨ht.1,htq.trans tq⟩ q ⟨ht.1.trans htq.le,tq⟩).trans_lt gap
      refine (dist_triangle _ (Xᵢ (φ i) q) _).trans_lt ?_
      exact (add_lt_add step hi').trans_eq (by ring)
    obtain ⟨N,hN⟩ := eventually_atTop.mp close
    refine ⟨N,fun i hi j hj => ?_⟩
    exact (dist_triangle_right _ _ (P q : ℝ)).trans_lt
      ((add_lt_add (hN i hi) (hN j hj)).trans_eq (add_halves ε))
  classical
  let X := fun t => if ht : t ∈ Ico s (T : ℝ) then (point t ht).choose else 0
  refine ⟨φ,T,z,X,hφ,T.property,hT,lim.snd_nhds.fst_nhds,?_⟩
  intro t ht
  simpa only [X,dif_pos ht] using (point t ht).choose_spec

end Cusp.StripNorm
