import FullCuspTube

/-!
# The actual field and its spacing on the common closed strip

There are two useful lower times. The whole comparison starts at a
fixed time b. A shorter strip, measured backwards from each contact,
is convenient for the scaling limit. Here the inverse identities,
positivity, convexity and the minimum are stated on the former strip.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) (h : g.Covered)

structure Incoming : Prop where
  physical : ∀ y, ∀ t ∈ Ico g.b (T h y), ∀ a ∈ Icc (-G.r) G.r,
    field h (event t (pos h 0 t y a) y) = state h 0 t y a ∧ 0 < pos h 1 t y a
  label : ∀ y, ∀ t ∈ Icc g.b (T h y), ∀ a ∈ Icc (-G.r) G.r,
    g.ℓ (state h 0 t y a - g.ref) = a
  position : ∀ y, ∀ t ∈ Icc g.b (T h y), ∀ a ∈ Icc (-G.r) G.r, ∀ j < 3,
    HasDerivAt (pos h j t y) (pos h (j+1) t y a) a
  pullback : ∀ y, ∀ t ∈ Icc g.b (T h y), ∀ a ∈ Icc (-G.r) G.r,
    HasDerivAt (state h 0 t y) (state h 1 t y a) a
  convexity : ∀ y, ∀ t ∈ Icc g.b (T h y), ∀ a ∈ Icc (-G.r) G.r,
    G.k ≤ pos h 3 t y a ∧ pos h 3 t y a ≤ G.K
  decrease : ∀ y, ∀ t ∈ Ioo g.b (T h y), ∀ a ∈ Icc (-G.r) G.r,
    ∃ c, G.a ≤ c ∧ c ≤ G.B ∧ HasDerivAt (fun s => pos h 1 s y a) (-c) t
  minimum : ∀ y, ∀ t ∈ Icc g.b (T h y),
    G.A h y t ∈ Ioo (-G.r) G.r ∧ pos h 2 t y (G.A h y t) = 0 ∧
    ∀ a ∈ Icc (-G.r) G.r,
      pos h 1 t y (G.A h y t) ≤ pos h 1 t y a ∧
      (pos h 1 t y a = pos h 1 t y (G.A h y t) ↔ a = G.A h y t)
  endpoint : ∀ y, G.A h y (T h y) = (chart h).center y ∧
    G.X h y (T h y) = (chart h).location y

theorem incoming : G.Incoming h := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,fun y => ⟨G.end_label h y,G.end_position h y⟩⟩
  · intro y t ht a ha
    have tc := Ico_subset_Icc_self ht
    have step := G.restrict ha
    have ac := Ioo_subset_Icc_self step
    rw [pos_eq h _ _ _ tc _ ac,state_eq h _ _ _ tc _ ac,pos_eq h _ _ _ tc _ ac,
      field_eq h (pick h y) _ (by
        rw [time_event,transverse_event]
        exact ⟨g.start.le.trans ht.1,ht.2⟩)]
    exact ⟨g.actual _ y t ht a step,g.positive _ y t ht a ac⟩
  · intro y t ht a ha
    rw [state_eq h _ _ _ ht _ (Ioo_subset_Icc_self (G.restrict ha))]
    exact g.amplitude _ y t ht a (G.restrict ha)
  · intro y t ht a ha j hj
    have step := G.restrict ha
    rw [pos_eq h _ _ _ ht _ (Ioo_subset_Icc_self step)]
    apply (g.pjet _ j (by omega) y t ht a step).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds step] with u hu
    exact pos_eq h _ _ _ ht _ (Ioo_subset_Icc_self hu)
  · intro y t ht a ha
    have step := G.restrict ha
    rw [state_eq h _ _ _ ht _ (Ioo_subset_Icc_self step)]
    apply (g.qjet (pick h y) 0 (by decide) y t ht a step).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds step] with u hu
    exact state_eq h _ _ _ ht _ (Ioo_subset_Icc_self hu)
  · intro y t ht a ha
    rw [pos_eq h _ _ _ ht _ (Ioo_subset_Icc_self (G.restrict ha))]
    exact G.bend _ y t ht a ha
  · intro y t ht a ha
    obtain ⟨diff,lo,hi⟩ := G.compress (pick h y) y t ht a ha
    refine ⟨_,lo,hi,?_⟩
    rw [neg_neg]
    apply diff.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
    exact pos_eq h _ y u (Ioo_subset_Icc_self hu) _ (Ioo_subset_Icc_self (G.restrict ha))
  · intro y t ht
    have root := (G.strip (pick h y)).A_root (y := y) ht
    have mem : G.A h y t ∈ Ioo (-G.r) G.r := root.1
    have ac := Ioo_subset_Icc_self (G.restrict (Ioo_subset_Icc_self mem))
    rw [pos_eq h 2 _ _ ht _ ac]
    refine ⟨mem,root.2.1,?_⟩
    intro a ha
    rw [pos_eq h 1 _ _ ht _ ac,pos_eq h 1 _ _ ht _ (Ioo_subset_Icc_self (G.restrict ha))]
    exact ⟨(G.strip (pick h y)).minimum (y := y) ht ha,
      (G.strip (pick h y)).minimum_iff (y := y) ht ha⟩

end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.incoming
