import SlabUniform

/-! A common limiting filter on the unbounded spacetime strip. Second
derivative bounds need only hold locally uniformly in the sequence. -/
namespace Cusp.FullRestart
open Set Filter
open scoped ContDiff Topology
noncomputable section

theorem compact_limit {Y : Type} [Nonempty Y] [TopologicalSpace Y] [T2Space Y]
    (p : Ultrafilter ℕ) (v : ℕ → Y) {K : Set Y} (hK : IsCompact K)
    (h : ∀ i, v i ∈ K) :
    limUnder (p : Filter ℕ) v ∈ K ∧ Tendsto v p (𝓝 (limUnder (p : Filter ℕ) v)) := by
  have hsub : ↑(p.map v) ≤ 𝓟 K := by
    rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
    exact mem_of_superset univ_mem (fun i _ => h i)
  obtain ⟨a,ha,hta⟩ := isCompact_iff_ultrafilter_le_nhds.mp hK _ hsub
  rw [Ultrafilter.coe_map] at hta
  change Tendsto v p (𝓝 a) at hta
  rw [hta.limUnder_eq]
  exact ⟨ha,hta⟩

variable {X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ X] [NormedSpace ℝ E] in
private theorem local_uniform {p : Filter ℕ} [p.NeBot]
    {v : ℕ → X → E} {V : X → E} {x : X} {C : ℝ}
    (lim : ∀ᶠ y in 𝓝 x, Tendsto (fun i => v i y) p (𝓝 (V y)))
    (lip : ∀ᶠ y in 𝓝 x, ∀ i, dist (v i y) (v i x) ≤ C * dist y x) :
    ContinuousAt V x ∧ TendstoUniformlyOnFilter v V p (𝓝 x) := by
  have hx := lim.self_of_nhds
  have small (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ y in 𝓝 x, C * dist y x < δ := by
    have t : Tendsto (fun y => C * dist y x) (𝓝 x) (𝓝 (C * dist x x)) :=
      tendsto_const_nhds.mul (tendsto_id.dist tendsto_const_nhds)
    rw [dist_self,mul_zero] at t
    exact t.eventually (gt_mem_nhds hδ)
  have cont : ContinuousAt V x := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [lim,lip,small δ hδ] with y hy hl hsm
    exact (le_of_tendsto (hy.dist hx) (Eventually.of_forall hl)).trans_lt hsm
  refine ⟨cont,Metric.tendstoUniformlyOnFilter_iff.mpr ?_⟩
  intro δ hδ
  have h : 0 < δ/3 := by positivity
  have hn := Metric.tendsto_nhds.mp hx _ h
  have hy := ((Metric.tendsto_nhds.mp cont _ h).and lip).and (small _ h)
  filter_upwards [hn.prod_mk hy] with z hz
  rcases z with ⟨i,y⟩
  obtain ⟨hi,⟨hy,hl⟩,hsm⟩ := hz
  calc dist (V y) (v i y)
    _ ≤ dist (V y) (V x) + dist (V x) (v i x) + dist (v i x) (v i y) :=
        dist_triangle4 _ _ _ _
    _ < δ := by rw [dist_comm (V x),dist_comm (v i x) (v i y)]; linarith [hl i]

/-- One ultrafilter suffices simultaneously at every point. Its value agrees
with any prescribed pointwise limit, even on a noncompact trace set. -/
theorem strip_limit [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (p : Ultrafilter ℕ) (U : ℕ → X → E) (hu : ∀ i, ContDiff ℝ ∞ (U i))
    {K : Set E} (hK : IsCompact K) {S : Set X} (hS : IsOpen S)
    (states : ∀ i, ∀ x ∈ S, U i x ∈ K)
    (bound : ∀ x ∈ S, ∃ C : ℝ, ∀ᶠ y in 𝓝 x, ∀ i, ‖fderiv ℝ (U i) y‖ ≤ C ∧
      ‖fderiv ℝ (fderiv ℝ (U i)) y‖ ≤ C) :
    let V := fun x => limUnder (p : Filter ℕ) (fun i => U i x)
    ∀ x ∈ S, V x ∈ K ∧ ContDiffAt ℝ 1 V x ∧
      Tendsto (fun i => U i x) p (𝓝 (V x)) ∧
      Tendsto (fun i => fderiv ℝ (U i) x) p (𝓝 (fderiv ℝ V x)) := by
  intro V
  let d i := fderiv ℝ (U i)
  let D x := limUnder (p : Filter ℕ) (fun i => d i x)
  have val (x) (hx : x ∈ S) := compact_limit p (fun i => U i x) hK (fun i => states i x hx)
  have lim (x) (hx : x ∈ S) : Tendsto (fun i => d i x) p (𝓝 (D x)) := by
    obtain ⟨C,hC⟩ := bound x hx
    apply (compact_limit p (fun i => d i x) (isCompact_closedBall 0 C) ?_).2
    intro i
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hC.self_of_nhds i).1
  have hder (i) : Differentiable ℝ (d i) :=
    (contDiff_infty_iff_fderiv.mp (contDiff_infty_iff_fderiv.mp (hu i)).2).1
  have local_jet (x) (hx : x ∈ S) : ContinuousAt D x ∧ HasFDerivAt V (D x) x := by
    obtain ⟨C,hC⟩ := bound x hx
    obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hC
    have lip : ∀ᶠ y in 𝓝 x, ∀ i, dist (d i y) (d i x) ≤ C * dist y x := by
      filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy i
      rw [dist_eq_norm,dist_eq_norm]
      exact (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hder i z) (fun _ hz => (sub hz i).2) (Metric.mem_closedBall_self hr.le) hy
    have ll : ∀ᶠ y in 𝓝 x, Tendsto (fun i => d i y) p (𝓝 (D y)) :=
      (hS.eventually_mem hx).mono lim
    obtain ⟨hc,hd⟩ := local_uniform ll lip
    refine ⟨hc,hasFDerivAt_of_tendstoUniformlyOnFilter (f := U) hd ?_ ?_⟩
    · exact Eventually.of_forall fun z => ((hu z.1).differentiable (by simp) z.2).hasFDerivAt
    · exact (hS.eventually_mem hx).mono fun y hy => (val y hy).2
  intro x hx
  refine ⟨(val x hx).1,contDiffAt_one_iff.mpr ⟨D,S,hS.mem_nhds hx,?_,?_⟩,
    (val x hx).2,?_⟩
  · exact fun y hy => (local_jet y hy).1.continuousWithinAt
  · exact fun y hy => (local_jet y hy).2
  · rw [(local_jet x hx).2.fderiv]
    exact lim x hx

end
end Cusp.FullRestart
#print axioms Cusp.FullRestart.strip_limit
