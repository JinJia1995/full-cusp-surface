import MHDFourCusp.RegularFace

/-!
# Continuation of every noncentral principal ray to the terminal slice

The speed bound gives a limiting position for each label. On the central
interval the terminal position is strictly increasing. Order of the
characteristics before the endpoint then separates all other principal
labels from the singular position. A ray with such a label ends either
inside the original subgraph or on the regular portion of its face.

In the second case we lower one graph away from the endpoint of this ray,
and obtain a smooth solution through that endpoint. Its inverse label is
identified by continuity on the overlap. Uniqueness of the forward
characteristics transfers every time derivative of the projected waves
from the regular chart on the closed time interval. The bound can depend
on the fixed label and order.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Filter Topology Set MHD MHD.Linearized
open PlaneRays (X α Background)
open PlaneFlow (Point Below)
open Wall (w mhd chartTime)
open Interaction (graph)
open scoped ContDiff

variable {ε η D r : ℝ} {T S : ℝ → ℝ} {C t a x : Family → ℝ}
  {U V : PlaneRays.Profile} {i j : Family} {b c s y z : ℝ} {K K' : Set State}

namespace Ready
variable (h : Ready ε η D r C T U t a x)
include h

theorem contact_positive (i : Family) : 0 < t i :=
  (h.tops.positive _).trans_eq (h.tops.contact i)

/-- Continue in physical variables through any point on the terminal
slice which lies on or below the original graph, except for the cusp. -/
theorem regular_at_terminal (ht : t i ≤ T z) (hne : z ≠ x i) :
    ∃ S V K, Regular S V ε ∧ Background S V 1 K ∧ Below S (t i,z) := by
  rcases ht.eq_or_lt with he|hi
  · have avoid (j) : z ≠ x j := by
      intro hz
      have hij := h.formation.endpoints.separation.time.injective
        (he.trans ((congrArg T hz).trans (h.tops.contact j)))
      exact hne (hij.symm ▸ hz)
    obtain ⟨P,f⟩ := h.tops.family
    obtain ⟨j,hj⟩ := f.cover z
    obtain ⟨H,g⟩ := lower_graph (f.smooth j) (f.positive j) (f.slope j)
      (f.tail j) (f.flat j) (avoid j)
    have low (k) : H (x k) < t k := by
      rcases eq_or_ne k j with rfl|hkj
      · exact g.strict.trans_eq (f.contact _)
      exact (g.below _).trans_lt (f.foreign _ _ hkj)
    have le (q) := (g.below q).trans (f.below j q)
    obtain ⟨K,B,ctrl⟩ := h.control
    have reach := h.formation.reach h.small ctrl h.initial h.tops.before h.separated
      g.smooth g.slope g.positive ⟨_,g.tail⟩
      (fun q => (le q).trans (le_max_left _ _)) low
    obtain ⟨S,V,v,hcap,hi⟩ := reach.cap (div_pos horizon_pos ctrl.pos)
      (fun q => (le q).trans_lt (h.tops.horizon_bound q))
    exact ⟨S,V,K,v,(ctrl.estimate _ _ v hcap).bg,(h.contact_positive i).le,
      he.trans_lt ((g.fixed.trans hj).symm.trans_lt (hi z))⟩
  · exact ⟨T,U,_,h.formation.regular,h.formation.background,(h.contact_positive i).le,hi⟩

/-- This limit uses only the common speed bound and works outside the
smaller terminal rectangle selected in the formation proof. -/
theorem ray_limit (i : Family) (hb : |b| ≤ 18) :
    ∃ y, Tendsto (fun s => X U i (s,b)) (𝓝[<] (t i)) (𝓝 y) := by
  have speed (u v) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v < t i) :
      |X U i (u,b) - X U i (v,b)| ≤ 2*(v-u) := by
    have k := h.formation.attained i v b ⟨hu.trans huv,hv⟩ hb
    have he : |X U i (u,α U i (v,X U i (v,b))) - X U i (v,b)| ≤ 2*(v-u) :=
      (h.formation.background.event_cone i k.below ⟨hu,huv⟩).2
    rwa [k.inverse] at he
  apply CompleteSpace.complete
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro δ hd
  let I := Ioo (max 0 (t i-δ/2)) (t i)
  have hI : I ∈ 𝓝[<] (t i) :=
    Ioo_mem_nhdsLT (max_lt (h.contact_positive i) (sub_lt_self _ (half_pos hd)))
  have ordered (u v) (hu : u ∈ I) (hv : v ∈ I) (hle : u ≤ v) :
      |X U i (u,b) - X U i (v,b)| < δ := by
    have h₀ := (max_lt_iff.mp hu.1).1
    exact (speed _ _ h₀.le hle hv.2).trans_lt (by linarith only [(max_lt_iff.mp hu.1).2,hv.2])
  refine ⟨_,image_mem_map hI,?_⟩
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [Real.dist_eq]
  rcases le_total u v with huv|hvu
  · exact ordered _ _ hu hv huv
  · rw [abs_sub_comm]
    exact ordered _ _ hv hu hvu

theorem ray_order (hb : |b| ≤ 18) (hc : |c| ≤ 18) (hbc : b < c)
    (hy : Tendsto (fun s => X U i (s,b)) (𝓝[<] (t i)) (𝓝 y))
    (hz : Tendsto (fun s => X U i (s,c)) (𝓝[<] (t i)) (𝓝 z)) : y ≤ z := by
  apply le_of_tendsto_of_tendsto hy hz
  filter_upwards [Ioo_mem_nhdsLT (h.contact_positive i)] with s hs
  have k := h.formation.attained i s b (Ioo_subset_Ico_self hs) hb
  have l := h.formation.attained i s c (Ioo_subset_Ico_self hs) hc
  exact ((k.travel.ordered l.travel hs.1.le).mpr hbc).le

/-- The witnesses of formation and of the physical singularity may
differ. The common incoming trajectory identifies the central position. -/
theorem central_positions (i : Family) :
    ∃ F : ℝ → ℝ, StrictMonoOn F (Icc (firstLabel i-r) (firstLabel i+r)) ∧
      a i ∈ Ioo (firstLabel i-r) (firstLabel i+r) ∧ F (a i) = x i ∧
      ∀ b ∈ Icc (firstLabel i-r) (firstLabel i+r),
        Tendsto (fun s => X U i (s,b)) (𝓝[<] (t i)) (𝓝 (F b)) := by
  obtain ⟨_,Y,_,_,_,_,_,_,hp,_,reg,_,_,_,_,_,_,_,mono,_⟩ := h.formation.formation i
  obtain ⟨_,_,_,_,_,_,_,_,_,hc,_⟩ := (h.formation.hit i).trace
  have ha : a i ∈ Ioo (firstLabel i-r) (firstLabel i+r) := hc.interior
  have limit (b) (hb : b ∈ Icc (firstLabel i-r) (firstLabel i+r)) :
      Tendsto (fun s => X U i (s,b)) (𝓝[<] (t i)) (𝓝 (Y (t i) b)) := by
    let I := Icc ((timingData i).time ε-η) (t i) ×ˢ Icc (firstLabel i-r) (firstLabel i+r)
    have hv : Tendsto (fun s : ℝ => (s,b)) (𝓝[<] (t i)) (𝓝[I] (t i,b)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · exact (show Tendsto id (𝓝[<] (t i)) (𝓝 (t i)) from nhdsWithin_le_nhds).prodMk_nhds
          tendsto_const_nhds
      filter_upwards [Ioo_mem_nhdsLT reg.base.start] with s hs
      exact ⟨Ioo_subset_Icc_self hs,hb⟩
    have hy := reg.base.closedX (t i,b) ⟨right_mem_Icc.mpr reg.base.start.le,hb⟩
    refine (hy.tendsto.comp hv).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact congrFun (hp.position s hs) b
  exact ⟨_,mono,ha,tendsto_nhds_unique (limit _ (Ioo_subset_Icc_self ha))
    (h.formation.hit i).singular.1.snd_nhds,limit⟩

/-- Insert a label in the strictly increasing central interval between
the specified label and the singular one. This also works for labels
outside the central interval. -/
theorem separate_position (hb : |b| ≤ 18) (hne : b ≠ a i)
    (hy : Tendsto (fun s => X U i (s,b)) (𝓝[<] (t i)) (𝓝 y)) : y ≠ x i := by
  obtain ⟨F,mono,ha,hx,lim⟩ := h.central_positions i
  have inside (c) (hc : c ∈ Icc (firstLabel i-r) (firstLabel i+r)) : |c| ≤ 18 := by
    have he := abs_le.mp (first_label_bound i)
    exact abs_le.mpr ⟨by linarith only [hc.1,he.1,h.small],by linarith only [hc.2,he.2,h.small]⟩
  have ha' := Ioo_subset_Icc_self ha
  rcases lt_or_gt_of_ne hne with hl|hl
  · obtain ⟨c,hc,hca⟩ := exists_between (max_lt hl ha.1)
    have h₁ := max_lt_iff.mp hc
    have hc' := Ioo_subset_Icc_self (show c ∈ Ioo (firstLabel i-r) (firstLabel i+r) from
      ⟨h₁.2,hca.trans ha.2⟩)
    exact ((h.ray_order hb (inside _ hc') h₁.1 hy (lim _ hc')).trans_lt
      ((mono hc' ha' hca).trans_eq hx)).ne
  · obtain ⟨c,hac,hc⟩ := exists_between (lt_min hl ha.2)
    have h₁ := lt_min_iff.mp hc
    have hc' := Ioo_subset_Icc_self (show c ∈ Ioo (firstLabel i-r) (firstLabel i+r) from
      ⟨ha.1.trans hac,h₁.2⟩)
    exact (hx.symm.trans_lt ((mono ha' hc' hac).trans_le
      (h.ray_order (inside _ hc') hb h₁.1 (lim _ hc') hy))).ne'

/-- For this fixed label a second regular solution starting from the same
datum contains the entire closed characteristic, including its endpoint. -/
theorem edge_continuation (hb : |b| ≤ 18) (hne : b ≠ a i) :
    ∃ S V K, Regular S V ε ∧ Background S V 1 K ∧ Attained S V i (t i) b := by
  obtain ⟨y,hy⟩ := h.ray_limit i hb
  have ht : Tendsto id (𝓝[<] (t i)) (𝓝 (t i)) := nhdsWithin_le_nhds
  have hty := ht.prodMk_nhds hy
  have h₁ : t i ≤ T y := by
    apply le_of_tendsto_of_tendsto ht ((h.tops.smooth.continuous.tendsto _).comp hy)
    filter_upwards [Ioo_mem_nhdsLT (h.contact_positive i)] with s hs
    exact (h.formation.attained i s b (Ioo_subset_Ico_self hs) hb).below.2.le
  obtain ⟨S,V,K,hv,bg,hz⟩ := h.regular_at_terminal h₁ (h.separate_position hb hne hy)
  have ha : α V i (t i,y) = b := by
    refine tendsto_nhds_unique_of_eventuallyEq
      ((bg.inverse i hz).1.continuousAt.tendsto.comp hty) tendsto_const_nhds ?_
    filter_upwards [Ioo_mem_nhdsLT (h.contact_positive i),
      hty.eventually (bg.open_below hz (h.contact_positive i))] with s hs hmem
    have k := h.formation.attained i s b (Ioo_subset_Ico_self hs) hb
    exact (bg.label_eq h.formation.background hmem k.below
      (fun z => (hv.datum.initial z).trans (h.formation.regular.datum.initial z).symm) i).trans
        k.inverse
  have k : Attained S V i (t i) (α V i (t i,y)) := attained_of_label bg i hz
  rw [ha] at k
  exact ⟨S,V,K,hv,bg,k⟩

end Ready

/-- Agreement of the physical germs and of the chart germs gives
agreement of the composed projected waves in a full neighborhood. -/
theorem Attained.same_pulled_wave (l : Attained T U i s b) (k : Attained S V i s b)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (hu : Regular T U ε) (hv : Regular S V ε) (hs : 0 < s) (j : Family) :
    w mhd j U ∘ graph (X U i) =ᶠ[𝓝 (s,b)] w mhd j V ∘ graph (X V i) := by
  have initial z := (hu.datum.initial z).trans (hv.datum.initial z).symm
  have hx := l.same_chart k bg bg' initial hs
  have hz : Below S (graph (X U i) (s,b)) := by
    change Below S (s,X U i (s,b))
    rw [hx.self_of_nhds]
    exact k.below
  have he : U =ᶠ[𝓝 (graph (X U i) (s,b))] V := bg.field_germ bg' l.below hz hs initial
  have hc : ContinuousAt (graph (X U i)) (s,b) :=
    continuousAt_fst.prodMk l.travel.smooth.continuousAt
  filter_upwards [hx,hc.tendsto.eventually (he.eventuallyEq_nhds)] with q hq hq'
  have hq'' : graph (X U i) q = graph (X V i) q := by simp only [graph,hq]
  simp only [Function.comp_apply,w,Interaction.component,← hq'',hq'.self_of_nhds,hq'.fderiv_eq]

theorem Attained.chartTime_smooth (l : Attained T U i s b)
    (bg : Background T U 1 K) (j : Family) (m : ℕ) :
    ContDiffAt ℝ ∞ (chartTime (w mhd j U ∘ graph (X U i)) m) (s,b) := by
  have hg : ContDiffAt ℝ ∞ (graph (X U i)) (s,b) :=
    contDiffAt_fst.prodMk l.travel.smooth
  have hw : ContDiffAt ℝ ∞ (w mhd j U) (graph (X U i) (s,b)) :=
    Wall.smooth_w mhd j (Entry.regular bg l.below)
  rw [WeakEstimate.chart_time]
  exact Commuted.T_smooth _ (hw.comp _ hg)

namespace Ready
variable (h : Ready ε η D r C T U t a x)
include h

/-- There is one common smooth chart for all projected waves of the
specified ray, independently of the number of differentiations. -/
theorem edge_extension (hb : |b| ≤ 18) (hne : b ≠ a i) :
    ∃ V : PlaneRays.Profile,
      (∀ s ∈ Icc 0 (t i), ∀ j m,
        ContDiffAt ℝ ∞ (chartTime (w mhd j V ∘ graph (X V i)) m) (s,b)) ∧
      ∀ s ∈ Ioo 0 (t i), ∀ j m,
        chartTime (w mhd j U ∘ graph (X U i)) m (s,b) =
          chartTime (w mhd j V ∘ graph (X V i)) m (s,b) := by
  obtain ⟨S,V,K,hv,bg,k⟩ := h.edge_continuation hb hne
  refine ⟨V,fun _ hs => (k.restrict bg hs).chartTime_smooth bg,?_⟩
  intro s hs j m
  have l := h.formation.attained i s b (Ioo_subset_Ico_self hs) hb
  have he := l.same_pulled_wave (k.restrict bg (Ioo_subset_Icc_self hs)) h.formation.background
    bg h.formation.regular hv hs.1 j
  rw [WeakEstimate.chart_time,WeakEstimate.chart_time]
  exact Commuted.T_congr m he

/-- The time derivatives have actual one-sided limits. This includes
the principal projection when the label differs from the critical one. -/
theorem edge_limit (hb : |b| ≤ 18) (hne : b ≠ a i) (j : Family) (m : ℕ) :
    ∃ c : ℝ, Tendsto (fun s => chartTime (w mhd j U ∘ graph (X U i)) m (s,b))
      (𝓝[<] (t i)) (𝓝 c) := by
  obtain ⟨V,hv,he⟩ := h.edge_extension hb hne
  have ht := h.contact_positive i
  have hv' := (hv _ (right_mem_Icc.mpr ht.le) j m).continuousAt
  have hl : Tendsto (fun s => (s,b)) (𝓝[<] (t i)) (𝓝 (t i,b)) :=
    (show Tendsto id (𝓝[<] (t i)) (𝓝 (t i)) from nhdsWithin_le_nhds).prodMk_nhds
      tendsto_const_nhds
  refine ⟨_,(hv'.tendsto.comp hl).congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact (he s hs j m).symm

/-- All orders through N and all projections are controlled by one
constant on the ray. The constant may depend on the label and on N. -/
theorem edge_bound (hb : |b| ≤ 18) (hne : b ≠ a i) (N : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Ioo 0 (t i), ∀ (j : Family) (m : ℕ), m ≤ N →
      |chartTime (w mhd j U ∘ graph (X U i)) m (s,b)| ≤ B := by
  obtain ⟨V,hv,he⟩ := h.edge_extension hb hne
  let f (q : Family × Fin (N+1)) (s : ℝ) :=
    chartTime (w mhd q.1 V ∘ graph (X V i)) q.2.val (s,b)
  have hc (q) : ContinuousOn (f q) (Icc 0 (t i)) := by
    intro s hs
    exact ((hv _ hs q.1 q.2.val).continuousAt.comp
      (f := fun u : ℝ => (u,b)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  choose C hC using fun q => isCompact_Icc.exists_bound_of_continuousOn (hc q)
  obtain ⟨B,hB⟩ := Finite.exists_le C
  refine ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  intro s hs j m hm
  let q : Family × Fin (N+1) := (j,⟨m,Nat.lt_succ_of_le hm⟩)
  rw [he s hs j m,← Real.norm_eq_abs]
  exact (hC q _ (Ioo_subset_Icc_self hs)).trans ((hB q).trans (le_max_left _ _))

/-- In particular the two boundary labels of any sufficiently small
symmetric interval about the singular label give regular edge estimates
for the transverse equations of the other three families. -/
theorem edge_regularity (i : Family) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ b, 0 < |b-a i| → |b-a i| ≤ r₀ → ∀ m : ℕ,
      ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Ico ((timingData i).time ε-η) (t i),
        ∀ j, j ≠ i → |chartTime (w mhd j U ∘ graph (X U i)) m (s,b)| ≤ B := by
  obtain ⟨_,_,ha,_⟩ := h.central_positions i
  have hl := abs_le.mp (first_label_bound i)
  refine ⟨1,zero_lt_one,?_⟩
  intro b hne hb m
  have hb' : |b| ≤ 18 := by
    have hd := abs_le.mp hb
    apply abs_le.mpr
    constructor <;> linarith only [hl.1,hl.2,ha.1,ha.2,hd.1,hd.2,h.small]
  obtain ⟨B,hB,hbnd⟩ := h.edge_bound hb' (sub_ne_zero.mp (abs_pos.mp hne)) m
  refine ⟨B,hB,fun s hs j _ => hbnd s ⟨?_,hs.2⟩ j m le_rfl⟩
  exact (by norm_num : (0:ℝ) < 73).trans_le ((h.formation.late i).trans hs.1)

end Ready
end MHDFourCusp.Regional
end
