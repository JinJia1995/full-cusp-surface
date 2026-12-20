import FullCuspUniformTrace
import FullCuspIncoming
import FullCuspBoundary

/-!
# Joint inversion up to the cusp surface

A lower bound for differences of positions, with arbitrary labels on
the same time slice, follows by subtracting a cubic primitive. This
gives the exponent one third for the inverse and for the state.

The label interval is compact, so closedness of the graph implies joint
continuity of the inverse on its entire closed image. In particular a
physical point may approach the cusp with both spatial coordinates and
time varying, subject only to remaining below the roof.
-/
namespace Cusp.FullAtlas.Cuts.Geometry
open Set Filter Cartesian FullBoundary
open scoped Topology
noncomputable section

variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : Cuts ι 2 E} (G : g.Geometry) {h : g.Covered}
  {y : Y 2} {t a b : ℝ}

private theorem lower_ordered (ht : t ∈ Icc g.b (T h y)) (ha : a ∈ Icc (-G.r) G.r)
    (hb : b ∈ Icc (-G.r) G.r) (order : a ≤ b) :
    G.k/24 * (b-a)^3 ≤ pos h 0 t y b - pos h 0 t y a := by
  let c := G.A h y t
  let f := fun x => pos h 0 t y x - G.k/6 * (x-c)^3
  have df (x : ℝ) (hx : x ∈ Icc (-G.r) G.r) :
      HasDerivAt f (pos h 1 t y x - G.k/2*(x-c)^2) x := by
    have dx := ((hasDerivAt_id' x).sub_const c).pow 3
    convert ((G.incoming h).position y t ht x hx 0 (by decide)).sub
      (dx.const_mul (G.k/6)) using 1
    norm_num
    ring
  have mon : MonotoneOn f (Icc (-G.r) G.r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x hx => (df x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (df x (interior_subset hx)).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(df x (interior_subset hx)).deriv]
    have mem := interior_subset hx
    have low := (G.strip (pick h y)).quadratic (y := y) ht mem
    have z := G.terminal_zero h y
    change (G.strip (pick h y)).m ((G.strip (pick h y)).top y) y = 0 at z
    have nonneg := (G.strip (pick h y)).m_antitone y |>.antitoneOn ht
      ((G.strip (pick h y)).top_mem y) ht.2
    rw [z] at nonneg
    rw [pos_eq h 1 y t ht x (Ioo_subset_Icc_self (G.restrict mem))]
    exact sub_nonneg.mpr ((le_add_of_nonneg_left nonneg).trans low.1)
  have compare := mon ha hb order
  dsimp only [f] at compare
  have rem := mul_nonneg (mul_nonneg G.convex.le (sub_nonneg.mpr order))
    (sq_nonneg (b+a-2*c))
  linarith only [compare,rem]

theorem label_cubic (ht : t ∈ Icc g.b (T h y)) (ha : a ∈ Icc (-G.r) G.r)
    (hb : b ∈ Icc (-G.r) G.r) :
    G.k/24 * |a-b|^3 ≤ |pos h 0 t y a-pos h 0 t y b| := by
  rcases le_total a b with hle|hle
  · rw [abs_sub_comm,abs_sub_comm (pos h 0 t y a),abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (G.lower_ordered ht ha hb hle).trans (le_abs_self _)
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact (G.lower_ordered ht hb ha hle).trans (le_abs_self _)

theorem slice_strict (ht : t ∈ Icc g.b (T h y)) :
    StrictMonoOn (pos h 0 t y) (Icc (-G.r) G.r) := by
  intro a ha b hb ab
  have hk := G.convex
  have hab := sub_pos.mpr ab
  exact sub_pos.mp (lt_of_lt_of_le (by positivity) (G.lower_ordered ht ha hb ab.le))

theorem state_control (ht : t ∈ Icc g.b (T h y)) (ha : a ∈ Icc (-G.r) G.r)
    (hb : b ∈ Icc (-G.r) G.r) :
    ‖state h 0 t y a - state h 0 t y b‖ ≤ g.C*|a-b| := by
  have bound (z : ℝ) (hz : z ∈ Icc (-G.r) G.r) : ‖state h 1 t y z‖ ≤ g.C := by
    have cont : Continuous (fun s => ‖state h 1 s y z‖) :=
      ((state_continuous h 1 (by decide)).comp
        (continuous_id.prodMk (continuous_const (y := (y,z))))).norm
    have bd : ∀ u ∈ Ioo g.b (T h y), ‖state h 1 u y z‖ ≤ g.C := by
      intro u hu
      rw [state_eq h 1 y u (Ioo_subset_Icc_self hu) z (Ioo_subset_Icc_self (G.restrict hz))]
      exact (g.first _ y u hu z (G.restrict hz)).2.1
    apply closure_minimal (t := {u | ‖state h 1 u y z‖ ≤ g.C}) (fun u hu => bd u hu)
      (isClosed_le cont continuous_const)
    rwa [closure_Ioo (show g.b < T h y from g.high' (pick h y) y).ne]
  have der (z : ℝ) (hz : z ∈ Icc (-G.r) G.r) :=
    (G.incoming h).pullback y t ht z hz
  rw [← Real.norm_eq_abs]
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun z hz => (der z hz).differentiableAt)
    (fun z hz => by rw [(der z hz).deriv];exact bound z hz) hb ha

def slab (h : g.Covered) : Set (Space 2) :=
  {p | time 2 p ∈ Icc g.b (T h (transverse p)) ∧ Cartesian.longitudinal 2 p ∈
    Icc (pos h 0 (time 2 p) (transverse p) (-G.r)) (pos h 0 (time 2 p) (transverse p) G.r)}

theorem slab_event (ht : t ∈ Icc g.b (T h y)) (ha : a ∈ Icc (-G.r) G.r) :
    event t (pos h 0 t y a) y ∈ G.slab h := by
  simp only [slab,mem_setOf_eq,time_event,transverse_event,long_event]
  have mon := (G.slice_strict ht).monotoneOn
  exact ⟨ht,mon (left_mem_Icc.mpr (neg_le_self G.rad.le)) ha ha.1,
    mon ha (right_mem_Icc.mpr (neg_le_self G.rad.le)) ha.2⟩

theorem label_exists {p : Space 2} (hp : p ∈ G.slab h) :
    ∃ u ∈ Icc (-G.r) G.r, pos h 0 (time 2 p) (transverse p) u = Cartesian.longitudinal 2 p := by
  apply intermediate_value_Icc (neg_le_self G.rad.le) _ hp.2
  exact fun x hx =>
    ((G.incoming h).position _ _ hp.1 x hx 0 (by decide)).continuousAt.continuousWithinAt

def label (h : g.Covered) (p : Space 2) : ℝ := by
  classical
  exact if hp : p ∈ G.slab h then (G.label_exists hp).choose else 0

theorem label_spec {p : Space 2} (hp : p ∈ G.slab h) :
    G.label h p ∈ Icc (-G.r) G.r ∧
      pos h 0 (time 2 p) (transverse p) (G.label h p) = Cartesian.longitudinal 2 p := by
  unfold label
  rw [dif_pos hp]
  exact (G.label_exists hp).choose_spec

theorem label_value (ht : t ∈ Icc g.b (T h y)) (ha : a ∈ Icc (-G.r) G.r) :
    G.label h (event t (pos h 0 t y a) y) = a := by
  have eq := G.label_spec (G.slab_event ht ha)
  simp only [time_event,transverse_event,long_event] at eq
  exact (G.slice_strict ht).injOn eq.1 ha eq.2

def extension (h : g.Covered) (p : Space 2) := state h 0 (time 2 p) (transverse p) (G.label h p)

theorem extension_value (ht : t ∈ Icc g.b (T h y)) (ha : a ∈ Icc (-G.r) G.r) :
    G.extension h (event t (pos h 0 t y a) y) = state h 0 t y a := by
  rw [extension,G.label_value ht ha,time_event,transverse_event]

theorem extension_actual {p : Space 2} (hp : p ∈ G.slab h) (hb : p ∈ below (T h)) :
    G.extension h p = field h p := by
  obtain ⟨mem,eq⟩ := G.label_spec hp
  have tm : time 2 p ∈ Ico g.b (T h (transverse p)) := ⟨hp.1.1,hb.2⟩
  have hi := G.restrict mem
  let i := pick h (transverse p)
  have val := g.actual i _ _ tm _ hi
  rw [← state_eq h 0 _ _ (Ico_subset_Icc_self tm) _ (Ioo_subset_Icc_self hi),
    ← pos_eq h 0 _ _ (Ico_subset_Icc_self tm) _ (Ioo_subset_Icc_self hi),eq,event_coordinates] at val
  exact val.symm.trans (field_eq h i p ⟨hb.1,hb.2⟩).symm


theorem label_continuous (h : g.Covered) : ContinuousOn (G.label h) (G.slab h) := by
  let I := Icc (-G.r) G.r
  let S := G.slab h
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let P := fun z : S × I =>
    pos h 0 (time 2 z.1.val) (transverse z.1.val) z.2.val
  let X := fun z : S × I => Cartesian.longitudinal 2 z.1.val
  have cp : Continuous P := (pos_continuous h 0 (by decide)).comp
    (((time 2).continuous.comp continuous_fst.subtype_val).prodMk
      ((continuous_transverse.comp continuous_fst.subtype_val).prodMk continuous_snd.subtype_val))
  have cx : Continuous X := (Cartesian.longitudinal 2).continuous.comp continuous_fst.subtype_val
  rw [continuousOn_iff_continuous_restrict]
  apply continuous_iff_isClosed.mpr
  intro W hw
  have eq : S.restrict (G.label h) ⁻¹' W =
      Prod.fst '' {z : S × I | P z = X z ∧ z.2.val ∈ W} := by
    ext p
    constructor
    · intro hp
      have spec := G.label_spec p.prop
      exact ⟨(p,⟨G.label h p,spec.1⟩),⟨spec.2,hp⟩,rfl⟩
    · rintro ⟨⟨p,u⟩,⟨hu,hw⟩,rfl⟩
      obtain ⟨mem,eq⟩ := G.label_spec p.prop
      change G.label h p.val ∈ W
      rw [(G.slice_strict p.prop.1).injOn mem u.prop (eq.trans hu.symm)]
      exact hw
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_eq cp cx).inter
    (hw.preimage continuous_snd.subtype_val))

theorem extension_continuous (h : g.Covered) :
    ContinuousOn (G.extension h) (G.slab h) :=
  (state_continuous h 0 (by decide)).comp_continuousOn
    ((time 2).continuous.continuousOn.prodMk (continuous_transverse.continuousOn.prodMk
      (G.label_continuous h)))

theorem slab_near_top (h : g.Covered) (ha : a ∈ Ioo (-G.r) G.r) (y : Y 2) :
    G.slab h ∈ 𝓝[below (T h)] (event (T h y) (pos h 0 (T h y) y a) y) := by
  let p := event (T h y) (pos h 0 (T h y) y a) y
  let X := Cartesian.longitudinal 2
  let P := fun u (q : Space 2) => pos h 0 (time 2 q) (transverse q) u
  have cp (u : ℝ) : Continuous (P u) := (pos_continuous h 0 (by decide)).comp
    ((time 2).continuous.prodMk (continuous_transverse.prodMk continuous_const))
  let O := {q | g.b < time 2 q} ∩ {q | P (-G.r) q < X q} ∩ {q | X q < P G.r q}
  have op : IsOpen O := ((isOpen_lt continuous_const (time 2).continuous).inter
    (isOpen_lt (cp _) X.continuous)).inter (isOpen_lt X.continuous (cp _))
  have mem : p ∈ O := by
    simp only [p,O,P,X,mem_inter_iff,mem_setOf_eq,clock_event,time_event,transverse_event,
      long_event]
    have mon := G.terminal_strict h y
    have mid := Ioo_subset_Icc_self ha
    exact ⟨⟨g.high' (pick h y) y,mon (left_mem_Icc.mpr (neg_le_self G.rad.le)) mid ha.1⟩,
      mon mid (right_mem_Icc.mpr (neg_le_self G.rad.le)) ha.2⟩
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨O,op.mem_nhds mem,?_⟩
  intro q hq
  exact ⟨⟨le_of_lt hq.1.1.1,hq.2.2.le⟩,le_of_lt hq.1.1.2,le_of_lt hq.1.2⟩

theorem state_limit (h : g.Covered) (ha : a ∈ Ioo (-G.r) G.r) (y : Y 2) :
    Tendsto (field h) (𝓝[below (T h)] (event (T h y) (pos h 0 (T h y) y a) y))
      (𝓝 (state h 0 (T h y) y a)) := by
  have mem := G.slab_event (early h y _ (final_mem h y)) (Ioo_subset_Icc_self ha)
  have sub := G.slab_near_top h ha y
  rw [← G.extension_value (early h y _ (final_mem h y)) (Ioo_subset_Icc_self ha)]
  apply ((G.extension_continuous h _ mem).tendsto.mono_left
    (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr sub))).congr'
  filter_upwards [sub,self_mem_nhdsWithin] with q hq hb
  exact G.extension_actual hq hb

include G in
theorem full_limit (h : g.Covered) (y : Y 2) :
    Tendsto (field h) (𝓝[below (T h)] ((chart h).contact y))
      (𝓝 (state h 0 (T h y) y ((chart h).center y))) := by
  have ha : (chart h).center y ∈ Ioo (-G.r) G.r := by
    rw [← G.end_label]
    exact G.interior_label (final_mem h y)
  exact G.state_limit h ha y


theorem holder (h : g.Covered) {y : Y 2} {t x z : ℝ}
    (hx : event t x y ∈ G.slab h) (hz : event t z y ∈ G.slab h) :
    let p := event t x y
    let q := event t z y
    G.k/24 * |G.label h p - G.label h q|^3 ≤ |x-z| ∧
    G.k/24 * ‖G.extension h p - G.extension h q‖^3 ≤ g.C^3 * |x-z| := by
  obtain ⟨ha,ea⟩ := G.label_spec hx
  obtain ⟨hb,eb⟩ := G.label_spec hz
  have ht := hx.1
  simp only [time_event,long_event,transverse_event] at ea eb ht
  have bd := G.label_cubic ht ha hb
  rw [ea,eb] at bd
  refine ⟨bd,?_⟩
  simp only [extension,time_event,transverse_event]
  have cube := pow_le_pow_left₀ (norm_nonneg _) (G.state_control ht ha hb) 3
  rw [mul_pow] at cube
  apply (mul_le_mul_of_nonneg_left cube (div_nonneg G.convex.le (by norm_num))).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left bd (pow_nonneg g.bound.le _)

/-- The cube of each difference is bounded to avoid conventions about
real fractional powers. The last limit is with respect to all spacetime
directions inside the physical domain. -/
structure Joint (G : g.Geometry) (h : g.Covered) : Prop where
  inverse : ContinuousOn (G.label h) (G.slab h)
  continuous : ContinuousOn (G.extension h) (G.slab h)
  incoming : EqOn (G.extension h) (field h) (G.slab h ∩ below (T h))
  values : ∀ y, ∀ t ∈ Icc g.b (T h y), ∀ a ∈ Icc (-G.r) G.r,
    let p := event t (pos h 0 t y a) y
    p ∈ G.slab h ∧ G.label h p = a ∧ G.extension h p = state h 0 t y a
  holder : ∀ y t x z, event t x y ∈ G.slab h → event t z y ∈ G.slab h →
    let p := event t x y
    let q := event t z y
    G.k/24 * |G.label h p - G.label h q|^3 ≤ |x-z| ∧
    G.k/24 * ‖G.extension h p - G.extension h q‖^3 ≤ g.C^3 * |x-z|
  roof : ∀ y, ∀ a ∈ Ioo (-G.r) G.r,
    Tendsto (field h) (𝓝[below (T h)] (event (T h y) (pos h 0 (T h y) y a) y))
      (𝓝 (state h 0 (T h y) y a))
  contact : ∀ y, Tendsto (field h) (𝓝[below (T h)] ((chart h).contact y))
    (𝓝 (state h 0 (T h y) y ((chart h).center y)))

theorem joint (h : g.Covered) : G.Joint h :=
  ⟨G.label_continuous h,G.extension_continuous h,fun _ hp => G.extension_actual hp.1 hp.2,
    fun _ _ ht _ ha => ⟨G.slab_event ht ha,G.label_value ht ha,G.extension_value ht ha⟩,
    fun _ _ _ _ => G.holder h,fun y _ ha => G.state_limit h ha y,G.full_limit h⟩

end
end Cusp.FullAtlas.Cuts.Geometry

#print axioms Cusp.FullAtlas.Cuts.Geometry.joint

