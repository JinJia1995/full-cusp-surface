import ConeBox

/-!
# From a smooth scalar inverse to the graph variables

The label equation fixes the derivatives of the position. Substituting
them in the chain rule gives the two spatial columns of the pulled back
state. The physical first jet therefore determines all the graph fields.
The eigenvector is only evaluated at the physical value and the slopes.
-/
namespace Cusp.FromGraph
open Set Filter Frame Normal Chain
open scoped ContDiff Topology
noncomputable section

variable {ι E κ D : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {a t : κ} {y : ι → κ} {b : Symbols ι E} {x : D}
  {q r : D → Q ι E} {Φ : D → ℝ} {l : D →L[ℝ] ℝ}
  {u : D → E} {A : E → E →L[ℝ] E} {U₀ : E}

def levelGraph (e : κ → D) (a : κ) (y : ι → κ) (l : D →L[ℝ] ℝ)
    (b : Symbols ι E) (u : D → E) (Φ : D → ℝ) : D → Q ι E :=
  recover a y b ∘ physicalJet e u ∘ graphMap e a l Φ

/-- Differentiate the scalar equation before using any of the graph identities. -/
theorem level_rates
    (ha : l (e a) = 1) (hy : ∀ i, l (e (y i)) = 0)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (hu : ContDiff ℝ ∞ u)
    (root : ∀ᶠ z in 𝓝 x, branchLabel e a l b U₀ u z (Φ z) = l z) :
    ∀ᶠ z in 𝓝 x, let p := physicalJet e u (graphMap e a l Φ z)
      directional e a Φ z * b.ℓ (p.2 a) = 1 ∧
      ∀ i, directional e (y i) Φ z = entrySlope a y b p i := by
  have hl : (b.ℓ ∘ fun z => u (graphMap e a l Φ z) - U₀) =ᶠ[𝓝 x] l := root
  filter_upwards [hl.eventuallyEq_nhds,Entry.diff_near hΦ] with z hz hφ
  let p := physicalJet e u (graphMap e a l Φ z)
  have hd := graphMap_deriv e a l hφ
  have du := (contDiff_infty_iff_fderiv.mp hu).1 (graphMap e a l Φ z)
  have dx := (du.hasFDerivAt.comp z hd).sub_const U₀
  have eq := ((b.ℓ.hasFDerivAt.comp z dx).congr_of_eventuallyEq hz.symm).unique l.hasFDerivAt
  have rate (i : κ) : b.ℓ (p.2 i) + (directional e i Φ z - l (e i)) * b.ℓ (p.2 a) =
      l (e i) := by
    have hi : b.ℓ (fderiv ℝ u (graphMap e a l Φ z)
        (e i + (directional e i Φ z - l (e i)) • e a)) = l (e i) :=
      DFunLike.congr_fun eq (e i)
    rw [map_add,map_smul,map_add,map_smul,smul_eq_mul] at hi
    exact hi
  have hj := rate a
  rw [ha,sub_mul,one_mul,← add_sub_assoc,add_comm,add_sub_cancel_right] at hj
  refine ⟨hj,?_⟩
  intro i
  have hi := rate (y i)
  rw [hy,sub_zero] at hi
  change directional e (y i) Φ z = -(b.ℓ (p.2 (y i)) / b.ℓ (p.2 a))
  rw [← neg_div,eq_div_iff (right_ne_zero_of_mul_eq_one hj)]
  exact eq_neg_of_add_eq_zero_right hi

variable [Fintype κ] [Fintype ι]

omit [Fintype ι] in
theorem level_jet_smooth (e : κ → D) (a : κ) (l : D →L[ℝ] ℝ)
    (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (physicalJet e u ∘ graphMap e a l Φ) := by
  have hg : ContDiff ℝ ∞ (graphMap e a l Φ) :=
    contDiff_id.add ((hΦ.sub l.contDiff).smul contDiff_const)
  have hj : ContDiff ℝ ∞ (physicalJet e u) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    exact hu.contDiffAt.prodMk (contDiffAt_pi.mpr fun i =>
      (Composition.smooth e [i] hu).contDiffAt)
  exact hj.comp hg

theorem levelGraph_smooth
    (hΦ : ContDiffAt ℝ ∞ Φ x) (hu : ContDiff ℝ ∞ u)
    (pos : 0 < branchSlope e a l b u x (Φ x))
    (hr : ContDiffAt ℝ ∞ b.R (Symbols.uk (levelGraph e a y l b u Φ x))) :
    ContDiffAt ℝ ∞ (levelGraph e a y l b u Φ) x := by
  have hn : b.ℓ ((physicalJet e u (graphMap e a l Φ x)).2 a) ≠ 0 := pos.ne'
  have hg : ContDiffAt ℝ ∞ (graphMap e a l Φ) x :=
    contDiffAt_id.add ((hΦ.sub l.contDiff.contDiffAt).smul contDiffAt_const)
  have hj : ContDiffAt ℝ ∞ (physicalJet e u) (graphMap e a l Φ x) :=
    hu.contDiffAt.prodMk (contDiffAt_pi.mpr fun i =>
      (Composition.smooth e [i] hu).contDiffAt)
  exact (recover_smooth y hn hr).comp x (hj.comp x hg)

/-- Inputs from the physical equation, its eigenpair and the plane reference.
No derivative of the scalar inverse or of the graph is prescribed. -/
structure LevelLaw (e : κ → D) (t a : κ) (y : ι → κ) (b : Symbols ι E)
    (r : D → Q ι E) (Φ : D → ℝ) (l : D →L[ℝ] ℝ) (u : D → E)
    (A : E → E →L[ℝ] E) (U₀ : E) (x : D) : Prop where
  time : l (e t) = 0
  label : l (e a) = 1
  transverse : ∀ i, l (e (y i)) = 0
  solution : ∀ᶠ p in 𝓝 (graphMap e a l Φ x), mixed e [t] u p +
    A (u p) (mixed e [a] u p) + (∑ i, b.D i (u p) (mixed e [y i] u p)) = 0
  matrix : ∀ᶠ p in 𝓝 (Symbols.uk (levelGraph e a y l b u Φ x)), A p.1 =
    b.M p + b.Λ p • ContinuousLinearMap.id ℝ E + ∑ i, p.2 i • b.D i p.1
  normalized : ∀ᶠ p in 𝓝 (Symbols.uk (levelGraph e a y l b u Φ x)), b.ℓ (b.R p) = 1
  kernel : ∀ᶠ p in 𝓝 (Symbols.uk (levelGraph e a y l b u Φ x)), b.M p (b.R p) = 0
  regular : ContDiffAt ℝ ∞ b.R (Symbols.uk (levelGraph e a y l b u Φ x))
  plane : ∀ᶠ z in 𝓝 x, H ι E (r z) = 0 ∧ (G ι E (r z)).2 = 0
  spacing : ∀ i, ∀ᶠ z in 𝓝 x, (G ι E (mixed e [y i] r z)).1 = 0

set_option maxHeartbeats 2100000 in
theorem LevelLaw.chartAt (h : LevelLaw e t a y b r Φ l u A U₀ x)
    (hΦ : ContDiffAt ℝ ∞ Φ x) (hu : ContDiff ℝ ∞ u)
    (root : ∀ᶠ z in 𝓝 x, branchLabel e a l b U₀ u z (Φ z) = l z)
    (pos : 0 < branchSlope e a l b u x (Φ x))
    (hq : q =ᶠ[𝓝 x] levelGraph e a y l b u Φ) :
    ChartData e t a y b q r Φ l u A U₀ x ∧ 0 < (q x).2.1.1 ∧ ContDiffAt ℝ ∞ q x := by
  have smooth := (levelGraph_smooth hΦ hu pos h.regular).congr_of_eventuallyEq hq
  have hj : 0 < (q x).2.1.1 := by
    rw [hq.eq_of_nhds]
    exact inv_pos.mpr pos
  have pull : (fun z => (q z).1) =ᶠ[𝓝 x] u ∘ graphMap e a l Φ := by
    filter_upwards [hq] with z hz
    rw [hz]
    rfl
  have hd (i : κ) : ∀ᶠ z in 𝓝 x, let p := physicalJet e u (graphMap e a l Φ z)
      directional e i (fun w => (q w).1) z = p.2 i + (directional e i Φ z - l (e i)) • p.2 a := by
    filter_upwards [pull.eventuallyEq_nhds,Entry.diff_near hΦ] with z hz hφ
    exact entry_pull i hφ
      ((contDiff_infty_iff_fderiv.mp hu).1 _) hz
  have rate := level_rates h.label h.transverse hΦ hu root
  have hk : ContinuousAt (fun z => Symbols.uk (q z)) x :=
    smooth.continuousAt.fst.prodMk smooth.continuousAt.snd.fst.snd
  refine ⟨⟨⟨h.time,h.label,h.transverse,pull,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,h.plane,h.spacing⟩,hj,smooth⟩
  · exact h.solution.mono fun p hp => ⟨(contDiff_infty_iff_fderiv.mp hu).1 p,hp⟩
  · rw [hq.eq_of_nhds]
    exact h.matrix
  · filter_upwards [pull,root] with z hz hroot
    rw [hz]
    exact hroot
  · rw [hq.eq_of_nhds]
    exact h.normalized
  · have hh : ∀ᶠ p in 𝓝 (Symbols.uk (q x)), b.M p (b.R p) = 0 := by
      rw [hq.eq_of_nhds]
      exact h.kernel
    exact hk.eventually hh
  · filter_upwards [hq,rate,hd a] with z hz hrate hdz
    let p := physicalJet e u (graphMap e a l Φ z)
    change directional e a (fun w => (q w).1) z = longitudinal b (q z)
    rw [hz]
    change directional e a (fun w => (q w).1) z =
      b.R (p.1,entrySlope a y b p) + (b.ℓ (p.2 a))⁻¹ •
        (p.2 a - b.ℓ (p.2 a) • b.R (p.1,entrySlope a y b p))
    have he : directional e a Φ z * b.ℓ (p.2 a) = 1 := hrate.1
    change directional e a (fun w => (q w).1) z = p.2 a +
      (directional e a Φ z - l (e a)) • p.2 a at hdz
    rw [hdz,h.label,sub_smul,one_smul,add_sub_cancel,
      ← eq_inv_of_mul_eq_one_left he,smul_sub,smul_smul,he,one_smul,add_sub_cancel]
  · intro i
    filter_upwards [hq,rate,hd (y i)] with z hz hrate hdz
    change directional e (y i) (fun w => (q w).1) z = (q z).2.2.2 i
    rw [hz,hdz,h.transverse,sub_zero,hrate.2 i]
    rfl
  · filter_upwards [hq,rate] with z hz hrate
    rw [hz]
    exact eq_inv_of_mul_eq_one_left hrate.1
  · intro i
    filter_upwards [hq,rate] with z hz hrate
    rw [hz]
    exact hrate.2 i

theorem LevelLaw.chart (h : LevelLaw e t a y b r Φ l u A U₀ x)
    (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u)
    (root : ∀ᶠ z in 𝓝 x, branchLabel e a l b U₀ u z (Φ z) = l z)
    (pos : 0 < branchSlope e a l b u x (Φ x))
    (hq : q =ᶠ[𝓝 x] levelGraph e a y l b u Φ) :
    ChartData e t a y b q r Φ l u A U₀ x ∧ 0 < (q x).2.1.1 ∧ ContDiffAt ℝ ∞ q x :=
  h.chartAt hΦ.contDiffAt hu root pos hq

omit [Fintype ι] [Fintype κ] in
/-- Extending the *function of the physical jet* preserves translations
of the graph. A cutoff in the ambient coordinates could destroy them. -/
theorem level_jet_periodic (e : κ → D) (a : κ) {v : D}
    (hl : l v = 0) (hΦ : Function.Periodic Φ v) (hu : Function.Periodic u v) :
    Function.Periodic (physicalJet e u ∘ graphMap e a l Φ) v := by
  intro z
  have hg : graphMap e a l Φ (z+v) = graphMap e a l Φ z + v := by
    simp only [graphMap,hΦ z,map_add,hl,add_zero]
    exact add_right_comm _ _ _
  simp only [Function.comp_apply,hg]
  refine Prod.ext (hu _) (funext fun i => ?_)
  have he : u = fun z => u (z+v) := funext fun z => (hu z).symm
  have hd := (congrArg (mixed e [i]) he).trans (StripNorm.mixed_translate e [i] u v)
  exact (congrFun hd (graphMap e a l Φ z)).symm

variable [FiniteDimensional ℝ E] {K : Set D}

set_option maxHeartbeats 2300000 in
/-- On a compact patch one smooth extension works at every point.
Here smoothness of the eigenvector is required on an open neighborhood,
since smoothness to each finite order at a point alone is insufficient. -/
theorem levelGraph_extend (hK : IsCompact K)
    (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u)
    (pos : ∀ x ∈ K, 0 < branchSlope e a l b u x (Φ x))
    (hr : ∀ x ∈ K, ∀ᶠ p in 𝓝 (Symbols.uk (levelGraph e a y l b u Φ x)),
      ContDiffAt ℝ ∞ b.R p) :
    ∃ q : D → Q ι E, ContDiff ℝ ∞ q ∧
      (∀ v : D, l v = 0 → Function.Periodic Φ v → Function.Periodic u v → Function.Periodic q v) ∧
      ∀ x ∈ K, q =ᶠ[𝓝 x] levelGraph e a y l b u Φ := by
  let P := physicalJet e u ∘ graphMap e a l Φ
  let U := interior {p | ContDiffAt ℝ ∞ (recover a y b) p}
  have hP : ContDiff ℝ ∞ P := level_jet_smooth e a l hΦ hu
  have hs : P '' K ⊆ U := by
    rintro _ ⟨x,hx,rfl⟩
    have hn : b.ℓ ((P x).2 a) ≠ 0 := (pos x hx).ne'
    have hc := (recover_smooth y hn (hr x hx).self_of_nhds).continuousAt
    have hk : ContinuousAt (fun p => Symbols.uk (recover a y b p)) (P x) :=
      hc.fst.prodMk hc.snd.fst.snd
    have hl : Continuous (fun p : E × (κ → E) => b.ℓ (p.2 a)) :=
      b.ℓ.continuous.comp ((continuous_apply a).comp continuous_snd)
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 (P x), ContDiffAt ℝ ∞ (recover a y b) p
    filter_upwards [hl.continuousAt.eventually_ne hn,hk.eventually (hr x hx)] with p hp hp'
    exact recover_smooth y hp hp'
  have hU : ContDiffOn ℝ ∞ (recover a y b) U := by
    intro p hp
    have h : ContDiffAt ℝ ∞ (recover a y b) p := interior_subset hp
    exact h.contDiffWithinAt
  obtain ⟨f,hf,agree⟩ := Localize.extend (hK.image hP.continuous) isOpen_interior hs hU
  refine ⟨f ∘ P,hf.comp hP,?_,?_⟩
  · intro v hl hv hu'
    exact fun z => congrArg f (level_jet_periodic e a hl hv hu' z)
  · intro x hx
    exact (agree _ (mem_image_of_mem P hx)).comp_tendsto hP.continuous.continuousAt

/-- Construct the stored graph on a compact patch from the scalar
inverse and the physical solution. -/
theorem LevelLaw.extend (hK : IsCompact K)
    (h : ∀ x ∈ K, LevelLaw e t a y b r Φ l u A U₀ x)
    (hΦ : ContDiff ℝ ∞ Φ) (hu : ContDiff ℝ ∞ u)
    (root : ∀ x ∈ K, ∀ᶠ z in 𝓝 x, branchLabel e a l b U₀ u z (Φ z) = l z)
    (pos : ∀ x ∈ K, 0 < branchSlope e a l b u x (Φ x))
    (hr : ∀ x ∈ K, ∀ᶠ p in 𝓝 (Symbols.uk (levelGraph e a y l b u Φ x)),
      ContDiffAt ℝ ∞ b.R p) :
    ∃ q : D → Q ι E, ContDiff ℝ ∞ q ∧
      (∀ v : D, l v = 0 → Function.Periodic Φ v → Function.Periodic u v → Function.Periodic q v) ∧
      ∀ x ∈ K, ChartData e t a y b q r Φ l u A U₀ x ∧ 0 < (q x).2.1.1 := by
  obtain ⟨q,hq,period,agree⟩ := levelGraph_extend hK hΦ hu pos hr
  refine ⟨q,hq,period,?_⟩
  intro x hx
  have localData := (h x hx).chart hΦ hu (root x hx) (pos x hx) (agree x hx)
  exact ⟨localData.1,localData.2.1⟩

end
end Cusp.FromGraph
