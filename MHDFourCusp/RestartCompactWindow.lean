import MHDFourCusp.PressureIntervalInverse

/-! Uniform windows around a continuous compact graph.
Positivity is required only on a neighborhood of the actual limiting graph. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Compression
open Set Filter Topology
open scoped Topology

/-- There is one time and longitudinal radius near a compact family of
interior points. The longitudinal displacement is measured from each
point's own limiting position, not from the origin. -/
theorem compact_graph_window {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {X : Y → ℝ} (hX : Continuous X)
    {G : Set (ℝ × Y × ℝ)} (hG : IsOpen G) {b : ℝ}
    (h0 : ∀ y ∈ K, (b,y,X y) ∈ G) :
    ∃ r > (0:ℝ), ∃ d > (0:ℝ), ∀ t ∈ Ioo (b-d) (b+d),
      ∀ y ∈ K, ∀ x ∈ Icc (X y-r) (X y+r), (t,y,x) ∈ G := by
  have hCont : Continuous (fun p : (ℝ × ℝ) × Y => (p.1.1,p.2,X p.2+p.1.2)) :=
    continuous_fst.fst.prodMk (continuous_snd.prodMk ((hX.comp continuous_snd).add continuous_fst.snd))
  have hLoc : ∀ y ∈ K, ∀ᶠ q : (ℝ × ℝ) × Y in 𝓝 ((b,0),y),
      (q.1.1,q.2,X q.2+q.1.2) ∈ G := by
    intro y hy
    exact hCont.continuousAt.eventually (hG.mem_nhds (by simpa only [add_zero] using h0 y hy))
  have hAll : ∀ᶠ q : ℝ × ℝ in 𝓝 (b,0), ∀ y ∈ K, (q.1,y,X y+q.2) ∈ G :=
    hK.eventually_forall_of_forall_eventually (P := fun (q : ℝ × ℝ) y => (q.1,y,X y+q.2) ∈ G) hLoc
  obtain ⟨δ,hδ,hSub⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨δ/2,half_pos hδ,δ, hδ,?_⟩
  intro t ht y hy x hx
  have hdist : dist (t,x-X y) (b,(0:ℝ)) < δ := by
    simp only [Prod.dist_eq,Prod.fst,Prod.snd,max_lt_iff,Real.dist_eq,sub_zero,abs_lt]
    exact ⟨⟨by linarith only [ht.1],by linarith only [ht.2]⟩,
      ⟨by linarith only [hx.1,hδ],by linarith only [hx.2,hδ]⟩⟩
  have hQ := hSub (show (t,x-X y) ∈ Metric.ball (b,0) δ from hdist) y hy
  simpa only [show X y + (x-X y) = x by ring] using hQ

/-- Uniform strict crossing persists on both ends of the compact
interval family, once it is known at the central time. -/
theorem compact_graph_crossing {Y : Type*} [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) {X level : Y → ℝ} (hX : Continuous X)
    (hLevel : Continuous level) {F : ℝ × Y × ℝ → ℝ} {b r : ℝ}
    (hF : ∀ y ∈ K, ContinuousAt F (b,y,X y-r) ∧ ContinuousAt F (b,y,X y+r))
    (h0 : ∀ y ∈ K, F (b,y,X y-r) < level y ∧ level y < F (b,y,X y+r)) :
    ∃ d > (0:ℝ), ∀ t ∈ Ioo (b-d) (b+d), ∀ y ∈ K,
      F (t,y,X y-r) < level y ∧ level y < F (t,y,X y+r) := by
  have hG₁ : Continuous (fun p : ℝ × Y => (p.1,p.2,X p.2-r)) :=
    continuous_fst.prodMk (continuous_snd.prodMk ((hX.comp continuous_snd).sub continuous_const))
  have hG₂ : Continuous (fun p : ℝ × Y => (p.1,p.2,X p.2+r)) :=
    continuous_fst.prodMk (continuous_snd.prodMk ((hX.comp continuous_snd).add continuous_const))
  have hP : ∀ y ∈ K, ∀ᶠ p : ℝ × Y in 𝓝 (b,y),
      F (p.1,p.2,X p.2-r) < level p.2 ∧ level p.2 < F (p.1,p.2,X p.2+r) := by
    intro y hy
    have hV : ContinuousAt (fun p : ℝ × Y => level p.2) (b,y) :=
      (hLevel.comp continuous_snd).continuousAt
    exact (((hF y hy).1.comp (f := fun p : ℝ × Y => (p.1,p.2,X p.2-r)) hG₁.continuousAt).eventually_lt hV (h0 y hy).1).and
      (hV.eventually_lt ((hF y hy).2.comp (f := fun p : ℝ × Y => (p.1,p.2,X p.2+r)) hG₂.continuousAt) (h0 y hy).2)
  have hAll : ∀ᶠ t : ℝ in 𝓝 b, ∀ y ∈ K, F (t,y,X y-r) < level y ∧ level y < F (t,y,X y+r) :=
    hK.eventually_forall_of_forall_eventually
      (P := fun t y => F (t,y,X y-r) < level y ∧ level y < F (t,y,X y+r)) hP
  obtain ⟨d,hd,hSub⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨d,hd,fun t ht => hSub ?_⟩
  change dist t b < d
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

end MHDFourCusp.Terminal.EntranceCell.Compression
end
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.compact_graph_window
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.compact_graph_crossing
