import MHDFourCusp.MHDWall

/-!
# Section 3. Following one weak component across all its strips

We cut the ray at the first remaining wall time. The induction retains
the first nontrivial piece of the remaining path. Transversality forces
a genuine change of derivatives there. Endpoints can lie on either
side of a wall, and a strip can meet the ray only at an endpoint.

An exterior chart has index `none`. In the chart `some i` we follow
the time derivatives at fixed label of the foreign family i.
-/
set_option autoImplicit false

namespace MHDFourCusp.Wall
open Set Filter Topology
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Data on a j-ray after the strips have separated. The j-label stays
outside its own open strip. The remaining strips are disjoint. -/
structure Ray (ι : Type*) where
  j : ι
  a : ℝ
  b : ℝ
  A : ℝ
  δ : ℝ
  order : a ≤ b
  width : 0 < A
  gap_pos : 0 < δ
  X : ι → Point → ℝ
  α : ι → Point → ℝ
  Y : ℝ → ℝ
  speed : ι → ℝ → ℝ
  sign : ι → ℝ
  segment : ∀ i, i ≠ j →
    Crossing.Segment (X i) (α i) Y (speed i) (speed j) (Icc a b) (sign i) δ
  own : ∀ t ∈ Icc a b, A ≤ |Crossing.label (α j) Y t|
  separated : ∀ t ∈ Icc a b, ∀ i k,
    |Crossing.label (α i) Y t| ≤ A → |Crossing.label (α k) Y t| ≤ A → i = k

namespace Ray
variable (P : Ray ι)

def lab (i : ι) (t : ℝ) := Crossing.label (P.α i) P.Y t
def z (t : ℝ) : Point := (t,P.Y t)
def q (i : ι) (t : ℝ) : Point := (t,P.lab i t)

def exterior (t : ℝ) : Prop := ∀ i, i ≠ P.j → P.A ≤ |P.lab i t|

def region : Option ι → Set ℝ
  | none => {t ∈ Icc P.a P.b | P.exterior t}
  | some i => {t ∈ Icc P.a P.b | i ≠ P.j ∧ |P.lab i t| ≤ P.A}

def hit (t : ℝ) := ∃ i, i ≠ P.j ∧ |P.lab i t| = P.A

/-- Only right endpoints are counted, so that the first wall is
not counted again by the tail of the path. -/
def events (s : ℝ) := {t ∈ Ioc s P.b | P.hit t}

omit [Fintype ι] in
theorem exterior_all {t : ℝ} (ht : t ∈ P.region none) :
    ∀ i, P.A ≤ |P.lab i t| := by
  intro i
  by_cases h : i = P.j
  · subst i
    exact P.own _ ht.1
  · exact ht.2 i h

omit [Fintype ι] in
theorem cover {t : ℝ} (ht : t ∈ Icc P.a P.b) : ∃ k, t ∈ P.region k := by
  by_cases h : P.exterior t
  · exact ⟨none,ht,h⟩
  unfold exterior at h
  push_neg at h
  obtain ⟨i,hi,hw⟩ := h
  exact ⟨some i,ht,hi,hw.le⟩

omit [Fintype ι] in
theorem overlap {t : ℝ} {k l : Option ι} (hk : t ∈ P.region k) (hl : t ∈ P.region l)
    (h : k ≠ l) : P.hit t := by
  cases k <;> cases l
  · exact (h rfl).elim
  · exact ⟨_,hl.2.1,le_antisymm hl.2.2 (hk.2 _ hl.2.1)⟩
  · exact ⟨_,hk.2.1,le_antisymm hk.2.2 (hl.2 _ hk.2.1)⟩
  · exact (h (congrArg some (P.separated t hk.1 _ _ hk.2.2 hl.2.2))).elim

omit [Fintype ι] in
theorem lab_cont {i : ι} (hi : i ≠ P.j) :
    ContinuousOn (P.lab i) (Icc P.a P.b) := by
  intro t ht
  have h := P.segment i hi
  exact (Crossing.label_derivative (h.chart t ht) (h.ray t ht)).continuousAt.continuousWithinAt

omit [Fintype ι] in
theorem closed (k : Option ι) : IsClosed (P.region k) := by
  cases k with
  | none =>
    have he : P.region none = Icc P.a P.b ∩
        ⋂ i : {i : ι // i ≠ P.j}, {t ∈ Icc P.a P.b | P.A ≤ |P.lab i.val t|} := by
      ext t
      simp only [region, mem_inter_iff, mem_setOf_eq, mem_iInter, Subtype.forall, exterior]
      exact ⟨fun h => ⟨h.1,fun i hi => ⟨h.1,h.2 i hi⟩⟩,fun h => ⟨h.1,fun i hi => (h.2 i hi).2⟩⟩
    rw [he]
    exact isClosed_Icc.inter (isClosed_iInter fun i =>
      isClosed_Icc.isClosed_le continuousOn_const (P.lab_cont i.property).abs)
  | some i =>
    by_cases h : i = P.j
    · subst i
      simp [region]
    · simp only [region,h,ne_eq,not_false_eq_true,true_and]
      exact isClosed_Icc.isClosed_le (P.lab_cont h).abs continuousOn_const

/-- A finite set of distinct wall times is bounded by the number of
family and sign pairs. This also rules out infinitely many wall times. -/
theorem events_card {s : ℝ} (hs : P.a ≤ s) (F : Finset ℝ) (hF : ↑F ⊆ P.events s) :
    F.card ≤ 2 * Fintype.card ι := by
  let t : Fin F.card → ℝ := fun k => (F.equivFin.symm k).val
  have hinj : Function.Injective t :=
    Subtype.val_injective.comp F.equivFin.symm.injective
  have ht (k) : t k ∈ P.events s := hF (F.equivFin.symm k).property
  exact wall_count (A := P.A) (convex_Icc _ _) P.segment t hinj
    (fun k => ⟨hs.trans (ht k).1.1.le,(ht k).1.2⟩) (fun k => (ht k).2)

theorem finite_events {s : ℝ} (hs : P.a ≤ s) : (P.events s).Finite := by
  by_contra h
  obtain ⟨F,hF,hcard⟩ := Set.Infinite.exists_subset_card_eq h (2 * Fintype.card ι + 1)
  have hw := P.events_card hs F hF
  omega

omit [Fintype ι] in
/-- A single chart cannot cover a neighbourhood of an interior hit.
For the exterior chart we use continuity to exclude a jump from one
side of the strip to the other. -/
theorem transverse {s t u : ℝ} {k : Option ι} (hs : s < t) (hu : t < u)
    (h : P.hit t) (hc : Icc s u ⊆ P.region k) : False := by
  obtain ⟨i,hi,ha⟩ := h
  have all : Icc s u ⊆ Icc P.a P.b := by
    intro y hy
    cases k <;> exact (hc hy).1
  have hs' := left_mem_Icc.mpr (hs.trans hu).le
  have hu' := right_mem_Icc.mpr (hs.trans hu).le
  have ht : t ∈ Icc s u := ⟨hs.le,hu.le⟩
  let g := fun y => P.sign i * P.lab i y
  have hm : StrictMonoOn g (Icc P.a P.b) :=
    (P.segment i hi).strictMono (convex_Icc _ _)
  have habs (y : ℝ) : |g y| = |P.lab i y| := by
    rw [show g y = _ from rfl,abs_mul,(P.segment i hi).sign,one_mul]
  have hl := hm (all hs') (all ht) hs
  have hr := hm (all ht) (all hu') hu
  have he : |g t| = P.A := (habs _).trans ha
  cases k with
  | some l =>
    have eq := P.separated _ (all ht) i l ha.le (hc ht).2.2
    subst l
    have h₁ := (abs_le.mp ((habs s).trans_le (hc hs').2.2)).1
    have h₂ := (abs_le.mp ((habs u).trans_le (hc hu').2.2)).2
    exact (abs_lt.mpr ⟨h₁.trans_lt hl,hr.trans_le h₂⟩).ne he
  | none =>
    have h₁ := (hc hs').2 i hi
    have h₂ := (hc hu').2 i hi
    rw [← habs] at h₁ h₂
    have low : g s ≤ 0 := by
      apply le_of_not_gt; intro e
      rw [abs_of_pos e] at h₁
      exact (hl.trans_le ((le_abs_self _).trans_eq he)).not_le h₁
    have high : 0 ≤ g u := by
      apply le_of_not_gt; intro e
      rw [abs_of_neg e] at h₂
      have ht' := (neg_le_abs (g t)).trans_eq he
      linarith
    have cont : ContinuousOn g (Icc s u) :=
      continuousOn_const.mul ((P.lab_cont hi).mono all)
    obtain ⟨v,hv,hz⟩ := intermediate_value_Icc (hs.trans hu).le cont (show (0:ℝ) ∈ _ from ⟨low,high⟩)
    have ha' := (hc hv).2 i hi
    rw [← habs,hz,abs_zero] at ha'
    exact P.width.not_le ha'

/-- There is one chart on a closed interval without interior hits.
At either endpoint this selection is made by closure from the interior. -/
theorem one_chart {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ Icc P.a P.b)
    (h : ∀ t ∈ Ioo a b, ¬ P.hit t) :
    ∃ k, Icc a b ⊆ P.region k := by
  classical
  obtain ⟨x,hx⟩ := Set.nonempty_Ioo.mpr hab
  obtain ⟨k,hk⟩ := P.cover (hsub (Ioo_subset_Icc_self hx))
  let C := ⋃ l : {l : Option ι // l ≠ k}, P.region l.val
  have hclosed : IsClosed C := isClosed_iUnion_of_finite fun l => P.closed l.val
  have cover : Ioo a b ⊆ P.region k ∪ C := by
    intro t ht
    obtain ⟨l,hl⟩ := P.cover (hsub (Ioo_subset_Icc_self ht))
    by_cases he : l = k
    · subst l
      exact Or.inl hl
    · exact Or.inr (mem_iUnion.mpr ⟨⟨l,he⟩,hl⟩)
  have dis (t : ℝ) (ht : t ∈ Ioo a b) (h1 : t ∈ P.region k) (h2 : t ∈ C) : False := by
    obtain ⟨l,hl⟩ := mem_iUnion.mp h2
    exact h t ht (P.overlap h1 hl l.property.symm)
  have hd : Ioo a b ∩ (P.region k ∩ C) = ∅ :=
    Set.eq_empty_of_forall_not_mem fun t h' => dis _ h'.1 h'.2.1 h'.2.2
  have inside := (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Ioo
    _ _ (P.closed k) hclosed cover hd).resolve_right (fun hC => dis x hx hk (hC hx))
  exact ⟨k, (closure_Ioo hab.ne ▸ closure_minimal inside (P.closed k) : Icc a b ⊆ P.region k)⟩

/-- The last piece can have zero length, accounting for a requested
terminal derivative on the side opposite to the arriving derivative. -/
inductive Partition : ℕ → ℝ → Option ι → Option ι → Prop where
  | last {s : ℝ} {k : Option ι} (hs : s ≤ P.b) (hsub : Icc s P.b ⊆ P.region k) :
      Partition 0 s k k
  | cut {n : ℕ} {s t : ℝ} {k l v : Option ι} (hst : s < t) (ht : t ≤ P.b)
      (hs : Icc s t ⊆ P.region k) (hkl : k ≠ l)
      (h : Partition n t l v) : Partition (n+1) s k v

variable {P} {s : ℝ} {k v : Option ι} {n : ℕ}

omit [Fintype ι] in
theorem Partition.initial (h : P.Partition n s k v) : s ∈ P.region k := by
  cases h with
  | last h hs => exact hs (left_mem_Icc.mpr h)
  | cut h _ hs _ _ => exact hs (left_mem_Icc.mpr h.le)

omit [Fintype ι] in
theorem Partition.first (h : P.Partition n s k v) (hs : s < P.b) :
    ∃ u, s < u ∧ Icc s u ⊆ P.region k := by
  cases h with
  | last _ h => exact ⟨_,hs,h⟩
  | cut ht _ h _ _ => exact ⟨_,ht,h⟩

variable (P)

/-- Cut at the earliest event and remove it. The remaining interval
does not count this same time, even if its first point lies on a wall. -/
private theorem build (hv : P.b ∈ P.region v) (hs : P.a ≤ s) (hb : s ≤ P.b)
    (F : Finset ℝ) (he : ∀ y, y ∈ F ↔ y ∈ P.events s) :
    ∃ k n, n ≤ F.card ∧ P.Partition n s k v := by
  classical
  induction F using Finset.strongInductionOn generalizing s
  · rename_i F ih
    by_cases hsb : s = P.b
    · subst s
      refine ⟨v,0,Nat.zero_le _,.last le_rfl ?_⟩
      simpa using (singleton_subset_iff.mpr hv)
    have hlt : s < P.b := lt_of_le_of_ne hb hsb
    by_cases hf : F.Nonempty
    · let t := F.min' hf
      have htF : t ∈ F := F.min'_mem hf
      have hte := (he t).mp htF
      have hst := hte.1.1
      have htb := hte.1.2
      have no (u : ℝ) (hu : u ∈ Ioo s t) (hh : P.hit u) : False := by
        have huF := (he u).mpr ⟨⟨hu.1,hu.2.le.trans htb⟩,hh⟩
        exact hu.2.not_le (F.min'_le u huF)
      obtain ⟨k,hk⟩ := P.one_chart hst (Icc_subset_Icc hs htb) no
      have hpos := Finset.card_pos.mpr hf
      rcases htb.eq_or_lt with hEq|ht
      · rw [hEq] at hk hst
        by_cases hvk : k = v
        · subst k
          exact ⟨v,0,Nat.zero_le _,.last hb hk⟩
        · refine ⟨k,1,hpos,.cut hst le_rfl hk hvk (.last le_rfl ?_)⟩
          simpa using (singleton_subset_iff.mpr hv)
      have hrem (y : ℝ) : y ∈ F.erase t ↔ y ∈ P.events t := by
        rw [Finset.mem_erase]
        constructor
        · rintro ⟨hne,hy⟩
          have hyt : t < y := lt_of_le_of_ne (F.min'_le y hy) hne.symm
          have hy' := (he y).mp hy
          exact ⟨⟨hyt,hy'.1.2⟩,hy'.2⟩
        · intro hy
          exact ⟨hy.1.1.ne',(he y).mpr ⟨⟨hst.trans hy.1.1,hy.1.2⟩,hy.2⟩⟩
      obtain ⟨l,n,hn,hrest⟩ := ih _ (Finset.erase_ssubset htF) (hs.trans hst.le) htb hrem
      have hkl : k ≠ l := by
        rintro rfl
        obtain ⟨u,hu,hsub⟩ := hrest.first ht
        apply P.transverse hst hu hte.2 (k := k)
        intro y hy
        rcases le_total y t with hy'|hy'
        · exact hk ⟨hy.1,hy'⟩
        · exact hsub ⟨hy',hy.2⟩
      rw [Finset.card_erase_of_mem htF] at hn
      exact ⟨k,n+1,by omega,.cut hst htb hk hkl hrest⟩
    · have no (t : ℝ) (ht : t ∈ Ioc s P.b) (h : P.hit t) : False :=
        hf ⟨t,(he t).mpr ⟨ht,h⟩⟩
      obtain ⟨k,hk⟩ := P.one_chart hlt (Icc_subset_Icc_left hs)
        (fun t ht => no t ⟨ht.1,ht.2.le⟩)
      have heq : k = v := by
        by_contra e
        exact no P.b ⟨hlt,le_rfl⟩ (P.overlap (hk (right_mem_Icc.mpr hb)) hv e)
      subst k
      exact ⟨v,0,Nat.zero_le _,.last hb hk⟩

/-- A partition exists for each requested representation at the last
point, with no more than two changes per family. -/
theorem partition (hv : P.b ∈ P.region v) :
    ∃ k n, n ≤ 2 * Fintype.card ι ∧ P.Partition n P.a k v := by
  classical
  have fin := P.finite_events (le_refl P.a)
  obtain ⟨k,n,hn,h⟩ := P.build hv le_rfl P.order fin.toFinset
    (fun _ => fin.mem_toFinset)
  exact ⟨k,n,hn.trans (P.events_card le_rfl _ fun _ h => fin.mem_toFinset.mp h),h⟩

end Ray

variable {R : ℝ → ℝ → Prop} {L a x y b : ℝ} {n : ℕ}

/-- A change of derivatives followed by the remainder of a route. -/
theorem Route.prepend (h : Route R L n y b) (hax : |x-a| ≤ L) (hxy : R x y) :
    Route R L (n+1) a b := by
  induction h with
  | piece hyb => exact .through (.piece hax) hxy hyb
  | through _ hc hp ih => exact .through (ih hxy) hc hp

namespace Ray

variable {P : Ray ι} {s : ℝ} {k v : Option ι}

omit [Fintype ι] in
theorem Partition.route (h : P.Partition n s k v) (W : Option ι → ℝ → ℝ)
    (piece : ∀ l u t, u ≤ t → Icc u t ⊆ P.region l → |W l t - W l u| ≤ L)
    (change : ∀ l r t, t ∈ P.region l → t ∈ P.region r → l ≠ r → R (W l t) (W r t)) :
    Route R L n (W k s) (W v P.b) := by
  induction h with
  | last hs hsub => exact .piece (piece _ _ _ hs hsub)
  | cut hst _ hsub hkl htail ih =>
    exact ih.prepend (piece _ _ _ hst.le hsub)
      (change _ _ _ (hsub (right_mem_Icc.mpr hst.le)) htail.initial hkl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {S : System E ι} {U : Field E} {K : Set E} {m : ℕ} {r : ℝ}

/-- The order-m quantity in the current representation. -/
def value (P : Ray ι) (S : System E ι) (U : Field E) (m : ℕ) : Option ι → ℝ → ℝ
  | none => fun t => spatial S P.j m U (P.z t)
  | some i => fun t => chartTime (w S P.j U ∘ Interaction.graph (P.X i)) m (P.q i t)

omit [Fintype ι] in
theorem physical_point {i : ι} (hi : i ≠ P.j) {t : ℝ} (ht : t ∈ Icc P.a P.b) :
    Interaction.graph (P.X i) (P.q i t) = P.z t := by
  have h := (P.segment i hi).chart t ht
  exact Prod.ext rfl h.point

/-- Wall hypotheses contain physical orders strictly below m only. -/
structure Walls (P : Ray ι) (S : System E ι) (U : Field E) (K : Set E)
    (m : ℕ) (r : ℝ) : Prop where
  chart : ∀ i t, t ∈ P.region none → t ∈ P.region (some i) →
    Chart S i U (P.X i) (P.q i t)
  states : ∀ t ∈ P.region none, U (P.z t) ∈ K
  lower : ∀ t ∈ P.region none, ∀ l k, k < m → |spatial S l k U (P.z t)| ≤ r

theorem Walls.change (h : Walls P S U K m r) (k l : Option ι) (t : ℝ)
    (hk : t ∈ P.region k) (hl : t ∈ P.region l) (hkl : k ≠ l) :
    Change S K m r (P.value S U m k t) (P.value S U m l t) := by
  cases k <;> cases l
  · exact (hkl rfl).elim
  · rename_i i
    have hp := physical_point hl.2.1 hl.1
    refine ⟨i,P.j,U,P.X i,P.q i t,hl.2.1,h.chart i t hk hl,?_,?_,?_⟩
    · rw [hp]; exact h.states t hk
    · rw [hp]; exact h.lower t hk
    · rw [hp]; exact Or.inl ⟨rfl,rfl⟩
  · rename_i i
    have hp := physical_point hk.2.1 hk.1
    refine ⟨i,P.j,U,P.X i,P.q i t,hk.2.1,h.chart i t hl hk,?_,?_,?_⟩
    · rw [hp]; exact h.states t hl
    · rw [hp]; exact h.lower t hl
    · rw [hp]; exact Or.inr ⟨rfl,rfl⟩
  · exact (hkl (congrArg some (P.separated t hk.1 _ _ hk.2.2 hl.2.2))).elim

theorem Walls.route (h : Walls P S U K m r) (hv : P.b ∈ P.region v)
    (piece : ∀ l u t, u ≤ t → Icc u t ⊆ P.region l →
      |P.value S U m l t - P.value S U m l u| ≤ L) :
    ∃ k n, P.a ∈ P.region k ∧ n ≤ 2 * Fintype.card ι ∧
      Route (Change S K m r) L n (P.value S U m k P.a) (P.value S U m v P.b) := by
  obtain ⟨k,n,hn,hp⟩ := P.partition hv
  exact ⟨k,n,hp.initial,hn,hp.route _ piece h.change⟩

end Ray
end
end MHDFourCusp.Wall
