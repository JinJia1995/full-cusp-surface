import MHDFourCusp.PlaneCutoff
import MHDFourCusp.Crossing

/-!
# Plane characteristics on a common subgraph

The physical speed need not have a global Lipschitz constant. Each backward
cone fits strictly under the graph. A cutoff on that cone gives existence.
For uniqueness one may localize instead on the union of two trajectories.
The resulting charts are therefore independent of every cutoff.

We use intervals with either orientation near time zero. Thus the equations
and the inverse identities hold on ambient neighborhoods at the initial slice.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneFlow
open Filter Set Topology
open scoped ContDiff
noncomputable section

/-- Regular trajectory joining time zero to time t. -/
structure Path (V : Scalar) (Y : ℝ → ℝ) (t : ℝ) : Prop where
  runs : Runs V Y (min 0 t) (max 0 t)
  regular : ∀ s ∈ uIcc 0 t, (s,Y s) ∈ safe V

def Travel (V : Scalar) (t a x : ℝ) : Prop :=
  ∃ Y, Path V Y t ∧ Y 0 = a ∧ Y t = x

/-- Forward position and inverse initial label. We use their values only
where a regular trajectory exists. -/
def position (V : Scalar) (q : Point) := Classical.epsilon (Travel V q.1 q.2)
def label (V : Scalar) (z : Point) := Classical.epsilon (fun a => Travel V z.1 a z.2)

variable {V F X : Scalar} {Y Z : ℝ → ℝ} {t a x b y : ℝ}

def trace (Y : ℝ → ℝ) (t : ℝ) := (fun s => (s,Y s)) '' uIcc 0 t

theorem Path.compact (h : Path V Y t) : IsCompact (trace Y t) :=
  isCompact_uIcc.image_of_continuousOn (continuousOn_id.prodMk h.runs.cont)

theorem Path.subset (h : Path V Y t) : trace Y t ⊆ safe V := by
  rintro _ ⟨s,hs,rfl⟩
  exact h.regular s hs

theorem Path.transfer (h : Path V Y t) (agree : ∀ z ∈ trace Y t, F =ᶠ[𝓝 z] V) :
    Runs F Y (min 0 t) (max 0 t) := by
  refine ⟨h.runs.cont,?_⟩
  intro s hs
  rw [(agree (s,Y s) ⟨s,Ioo_subset_Icc_self hs,rfl⟩).self_of_nhds]
  exact h.runs.ode s hs

/-- Agreement at an arbitrary time fixes the whole trajectory. -/
theorem Path.unique (h : Path V Y t) (k : Path V Z t)
    {s : ℝ} (hs : s ∈ uIcc 0 t) (e : Y s = Z s) : EqOn Y Z (uIcc 0 t) := by
  obtain ⟨F,hf,eq⟩ := localize (h.compact.union k.compact) (union_subset h.subset k.subset)
  exact hf.unique (h.transfer (fun z hz => eq z (Or.inl hz)))
    (k.transfer (fun z hz => eq z (Or.inr hz))) hs e

theorem Path.restrict (h : Path V Y t) {s : ℝ} (hs : s ∈ uIcc 0 t) : Path V Y s :=
  ⟨h.runs.mono (le_min (min_le_left ..) hs.1) (max_le (le_max_left ..) hs.2),
    fun u hu => h.regular u (uIcc_subset_uIcc_left hs hu)⟩

theorem Travel.forward (h : Travel V t a x) (k : Travel V t a y) : x = y := by
  obtain ⟨Y,h,rfl,rfl⟩ := h
  obtain ⟨Z,k,e,rfl⟩ := k
  exact h.unique k left_mem_uIcc e.symm right_mem_uIcc

theorem Travel.backward (h : Travel V t a x) (k : Travel V t b x) : a = b := by
  obtain ⟨Y,h,rfl,rfl⟩ := h
  obtain ⟨Z,k,rfl,e⟩ := k
  exact h.unique k right_mem_uIcc e.symm left_mem_uIcc

theorem Travel.position_eq (h : Travel V t a x) : position V (t,a) = x :=
  (show Travel V t a (position V (t,a)) from
    Classical.epsilon_spec (p := Travel V t a) ⟨x,h⟩).forward h

theorem Travel.label_eq (h : Travel V t a x) : label V (t,x) = a :=
  (show Travel V t (label V (t,x)) x from
    Classical.epsilon_spec (p := fun b => Travel V t b x) ⟨a,h⟩).backward h

theorem Path.position_eq (h : Path V Y t) {s : ℝ} (hs : s ∈ uIcc 0 t) :
    position V (s,Y 0) = Y s :=
  (show Travel V s (Y 0) (Y s) from ⟨Y,h.restrict hs,rfl,rfl⟩).position_eq

theorem Path.label_eq (h : Path V Y t) {s : ℝ} (hs : s ∈ uIcc 0 t) :
    label V (s,Y s) = Y 0 :=
  (show Travel V s (Y 0) (Y s) from ⟨Y,h.restrict hs,rfl,rfl⟩).label_eq

private theorem tube {S : Set Point} (hs : IsOpen S) (h : Continuous X)
    (inside : ∀ u ∈ uIcc 0 t, (u,X (u,a)) ∈ S) :
    ∀ᶠ z : Point in 𝓝 (t,a), ∀ u ∈ uIcc 0 z.1, (u,X (u,z.2)) ∈ S := by
  obtain ⟨I,J,hi,hj,si,sj,sub⟩ := generalized_tube_lemma
    (isCompact_uIcc (a := 0) (b := t)) (isCompact_singleton (x := a))
    (hs.preimage (continuous_fst.prodMk h)) (by
      rintro ⟨u,c⟩ ⟨hu,hc⟩
      change c = a at hc
      subst c
      exact inside u hu)
  obtain ⟨l,r,ht,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hi.mem_nhds (si right_mem_uIcc))
  filter_upwards [continuous_fst.continuousAt (x := (t,a)) |>.eventually
    (isOpen_Ioo.eventually_mem ht), continuous_snd.continuousAt (x := (t,a)) |>.eventually
    (hj.eventually_mem (sj rfl))] with z hz hz' u hu
  apply sub (a := (u,z.2))
  refine ⟨?_,hz'⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hu with e|e
  · exact si e
  · apply hsub
    rcases mem_uIcc.mp e with e|e
    · exact ⟨ht.1.trans_le e.1,e.2.trans_lt hz.2⟩
    · exact ⟨hz.1.trans_le e.1,e.2.trans_lt ht.2⟩

/-- A single smooth extension computes the physical flow on an open set of
labels and times, with the complete intervening trajectories. -/
theorem Travel.patch (h : Travel V t a x) :
    ∃ F X, Flow F X ∧ ∀ᶠ z : Point in 𝓝 (t,a),
      Travel V z.1 z.2 (X z) ∧ ∀ s ∈ uIcc 0 z.1,
        position V (s,z.2) = X (s,z.2) ∧ F =ᶠ[𝓝 (s,X (s,z.2))] V := by
  obtain ⟨Y,hy,rfl,rfl⟩ := h
  obtain ⟨F,hf,agree⟩ := localize hy.compact hy.subset
  obtain ⟨X,hx⟩ := hf.flow
  have e : EqOn (fun u => X (u,Y 0)) Y (uIcc 0 t) :=
    hf.unique (hx.runs _ _ _) (hy.transfer agree) left_mem_uIcc (hx.origin _)
  let S := safe V ∩ interior {p | F p = V p}
  have inside : ∀ u ∈ uIcc 0 t, (u,X (u,Y 0)) ∈ S := by
    intro u hu
    rw [show X (u,Y 0) = Y u from e hu]
    exact ⟨hy.regular u hu, mem_interior_iff_mem_nhds.mpr (agree _ ⟨u,hu,rfl⟩)⟩
  refine ⟨F,X,hx,?_⟩
  filter_upwards [tube (isOpen_interior.inter isOpen_interior) hx.continuous inside] with z hz
  have eq : ∀ s ∈ uIcc 0 z.1, F =ᶠ[𝓝 (s,X (s,z.2))] V :=
    fun s hs => mem_interior_iff_mem_nhds.mp (hz s hs).2
  have hp : Path V (fun s => X (s,z.2)) z.1 := by
    refine ⟨⟨(hx.runs _ _ _).cont,?_⟩,fun s hs => (hz s hs).1⟩
    intro s hs
    rw [← (eq s (Ioo_subset_Icc_self hs)).self_of_nhds]
    exact hx.ode _ _
  refine ⟨⟨_,hp,hx.origin _,rfl⟩,fun s hs => ⟨?_,eq s hs⟩⟩
  simpa only [hx.origin] using hp.position_eq hs

theorem Travel.near (h : Travel V t a x) :
    ∀ᶠ z : Point in 𝓝 (t,a), Travel V z.1 z.2 (position V z) := by
  obtain ⟨_,X,_,near⟩ := h.patch
  filter_upwards [near] with z hz
  rw [show position V z = X z from hz.1.position_eq]
  exact hz.1

theorem Travel.smooth (h : Travel V t a x) : ContDiffAt ℝ ∞ (position V) (t,a) := by
  obtain ⟨_,X,hx,near⟩ := h.patch
  exact hx.smooth.contDiffAt.congr_of_eventuallyEq (near.mono fun _ hz => hz.1.position_eq)

theorem Travel.speed (h : Travel V t a x) : fderiv ℝ (position V) (t,a) (1,0) = V (t,x) := by
  obtain ⟨F,X,hx,near⟩ := h.patch
  have e : position V =ᶠ[𝓝 (t,a)] X := near.mono fun _ hz => hz.1.position_eq
  rw [e.fderiv_eq,hx.speed,(near.self_of_nhds.2 t right_mem_uIcc).2.self_of_nhds]
  rw [← e.self_of_nhds,h.position_eq]

theorem Travel.ode (h : Travel V t a x) :
    HasDerivAt (fun u => position V (u,a)) (V (t,x)) t := by
  have d := (h.smooth.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t a))
  rw [h.speed] at d
  exact d

/-- Exact spacing, including its normalization at time zero. -/
theorem Travel.spacing (h : Travel V t a x) :
    fderiv ℝ (position V) (t,a) (0,1) = jac V (position V) (t,a) := by
  obtain ⟨F,X,hx,near⟩ := h.patch
  have e : position V =ᶠ[𝓝 (t,a)] X := near.mono fun _ hz => hz.1.position_eq
  rw [e.fderiv_eq,hx.spacing]
  unfold jac primitive
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  obtain ⟨e₁,e₂⟩ := near.self_of_nhds.2 s hs
  dsimp [dx] at *
  rw [e₁,e₂.fderiv_eq]

theorem Travel.crossing (h : Travel V t a x) :
    Crossing.ChartAt (position V) (label V) (t,x) (V (t,x)) := by
  constructor
  · rw [h.label_eq]
    exact h.smooth.of_le (by simp)
  · rw [h.label_eq]
    exact h.position_eq
  · rw [h.label_eq]
    exact h.near.mono fun _ hz => hz.label_eq
  · rw [h.label_eq]
    exact h.speed
  · rw [Crossing.spacing,h.label_eq,h.spacing]
    exact Real.exp_pos _

theorem Travel.inverse_smooth (h : Travel V t a x) : ContDiffAt ℝ ∞ (label V) (t,x) := by
  obtain ⟨F,X,hx,near⟩ := h.patch
  let P := fun q : Point => (q.1,X q)
  let G := fun p : Point => (p.1,label V p)
  let T := ContinuousLinearMap.fst ℝ ℝ ℝ
  let c := F (t,X (t,a))
  let J := jac F X (t,a)
  let L := c • T + J • ContinuousLinearMap.snd ℝ ℝ ℝ
  let R := Crossing.inverseRow c J
  have hj : J ≠ 0 := (Real.exp_pos _).ne'
  have left : Function.LeftInverse (T.prod R) (T.prod L) := by
    rintro ⟨r,s⟩
    change (r,Crossing.inverseRow c J (r,c*r+J*s)) = (r,s)
    rw [Crossing.inverseRow_apply,add_sub_cancel_left,mul_div_cancel_left₀ _ hj]
  have right : Function.RightInverse (T.prod R) (T.prod L) := by
    rintro ⟨r,s⟩
    change (r,c*r+J*Crossing.inverseRow c J (r,s)) = (r,s)
    rw [Crossing.inverseRow_apply,mul_div_cancel₀ _ hj,add_sub_cancel]
  let e := ContinuousLinearEquiv.equivOfInverse (T.prod L) (T.prod R) left right
  have hP : ContDiffAt ℝ ∞ P (t,a) := contDiffAt_fst.prodMk hx.smooth.contDiffAt
  have hD : HasFDerivAt P (e : Point →L[ℝ] Point) (t,a) :=
    hasFDerivAt_fst.prodMk (hx.derivative (t,a))
  have hG : ∀ᶠ q in 𝓝 (t,a), G (P q) = q :=
    near.mono fun _ hq => Prod.ext rfl hq.1.label_eq
  have ho : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  have eq := (hP.hasStrictFDerivAt' hD ho).localInverse_unique hG
  have hg : ContDiffAt ℝ ∞ G (P (t,a)) :=
    (hP.to_localInverse hD ho).congr_of_eventuallyEq eq
  have e₀ : P (t,a) = (t,x) := Prod.ext rfl (near.self_of_nhds.1.forward h)
  rw [e₀] at hg
  exact hg.snd

/-- The backward cone for the speed bound 2. -/
def cone (p : Point) := {z : Point | z.1 ∈ Icc 0 p.1 ∧ |z.2-p.2| ≤ 2*(p.1-z.1)}

theorem compact_cone (p : Point) : IsCompact (cone p) := by
  apply ((isCompact_Icc (a := (0:ℝ)) (b := p.1)).prod
    (isCompact_Icc (a := p.2-2*p.1) (b := p.2+2*p.1))).of_isClosed_subset
  · exact (isClosed_Icc.preimage continuous_fst).inter (isClosed_le
      (continuous_snd.sub continuous_const).abs
      (continuous_const.mul (continuous_const.sub continuous_fst)))
  · rintro z ⟨hz,he⟩
    have hb := abs_le.mp he
    exact ⟨hz,by constructor <;> linarith [hz.1,hb.1,hb.2]⟩

def Below (R : ℝ → ℝ) (p : Point) : Prop := 0 ≤ p.1 ∧ p.1 < R p.2

def Slope (R : ℝ → ℝ) : Prop := ∀ z w, R z - R w ≤ 1/2 * |z-w|

variable {R : ℝ → ℝ} {p : Point}

theorem Below.cone_subset (hp : Below R p) (hr : Slope R) : cone p ⊆ {z | Below R z} := by
  rintro z ⟨hz,he⟩
  rw [abs_sub_comm] at he
  exact ⟨hz.1,by linarith [hr p.2 z.2,hp.2]⟩

theorem Runs.distance {r s : ℝ} (h : Runs V Y r s)
    (bound : ∀ u ∈ Ioo r s, |V (u,Y u)| ≤ 2) (hrs : r ≤ s) :
    |Y r - Y s| ≤ 2*(s-r) := by
  rcases hrs.eq_or_lt with e|l
  · simp [e]
  obtain ⟨u,hu,d⟩ := exists_hasDerivAt_eq_slope Y (fun v => V (v,Y v)) l h.cont h.ode
  have b := bound u hu
  rw [d,abs_div,abs_of_pos (sub_pos.mpr l),div_le_iff₀ (sub_pos.mpr l),
    abs_sub_comm] at b
  exact b

theorem Path.cone (h : Path V Y t) (ht : 0 ≤ t) {s : ℝ} (hs : s ∈ Icc 0 t) :
    (s,Y s) ∈ PlaneFlow.cone (t,Y t) := by
  refine ⟨hs,?_⟩
  have hr := h.runs
  rw [min_eq_left ht,max_eq_right ht] at hr
  apply (hr.mono hs.1 le_rfl).distance _ hs.2
  intro u hu
  have hu' : u ∈ uIcc 0 t := by
    rw [uIcc_of_le ht]
    exact ⟨hs.1.trans hu.1.le,hu.2.le⟩
  have safeAt : ∀ᶠ z in 𝓝 (u,Y u), ContDiffAt ℝ ∞ V z ∧ |V z| < 2 :=
    mem_interior_iff_mem_nhds.mp (h.regular u hu')
  exact safeAt.self_of_nhds.2.le

/-- No two labels on a time slice can change order, even if that
slice has several connected components. -/
theorem Travel.ordered (h : Travel V t a x) (k : Travel V t b y) (ht : 0 ≤ t) :
    x < y ↔ a < b := by
  obtain ⟨Y,h,rfl,rfl⟩ := h
  obtain ⟨Z,k,rfl,rfl⟩ := k
  obtain ⟨F,hf,eq⟩ := localize (h.compact.union k.compact) (union_subset h.subset k.subset)
  have hy := h.transfer (fun z hz => eq z (Or.inl hz))
  have hz := k.transfer (fun z hz => eq z (Or.inr hz))
  rw [min_eq_left ht,max_eq_right ht] at hy hz
  rw [← sub_pos,hf.difference ht hz hy,mul_pos_iff_of_pos_right (Real.exp_pos _),sub_pos]

/-- Construct the backward characteristic without assuming any characteristic
chart, and without closing the domain at the singular graph. -/
theorem exists_path (ht : 0 ≤ t) (hk : cone (t,x) ⊆ safe V) :
    ∃ Y, Path V Y t ∧ Y t = x := by
  obtain ⟨F,hf,eq⟩ := localize (compact_cone (t,x)) hk
  obtain ⟨Y,hy,he⟩ := hf.exists_runs (show t ∈ Icc 0 t from ⟨ht,le_rfl⟩) x
  have inside (s : ℝ) (hs : s ∈ Icc 0 t) : (s,Y s) ∈ cone (t,x) := by
    refine ⟨hs,?_⟩
    change |Y s - x| ≤ 2*(t-s)
    rw [← he]
    exact (hy.mono hs.1 le_rfl).distance (fun _ _ => hf.bound _) hs.2
  refine ⟨Y,⟨?_,?_⟩,he⟩
  · rw [min_eq_left ht,max_eq_right ht]
    refine ⟨hy.cont,?_⟩
    intro s hs
    rw [← (eq _ (inside s (Ioo_subset_Icc_self hs))).self_of_nhds]
    exact hy.ode s hs
  · rw [uIcc_of_le ht]
    exact fun s hs => hk (inside s hs)

theorem exists_unique_label (ht : 0 ≤ t) (hk : cone (t,x) ⊆ safe V) :
    ∃! a, Travel V t a x := by
  obtain ⟨Y,hy,e⟩ := exists_path ht hk
  have h : Travel V t (Y 0) x := ⟨Y,hy,rfl,e⟩
  exact ⟨_,h,fun _ k => k.backward h⟩

/-- The ray from an arbitrary physical endpoint, parametrized by time. -/
def ray (V : Scalar) (p : Point) (s : ℝ) := position V (s,label V p)

structure Velocity (R : ℝ → ℝ) (V : Scalar) : Prop where
  slope : Slope R
  regular : ∀ z, Below R z → z ∈ safe V

theorem Velocity.travel (h : Velocity R V) (hp : Below R p) :
    Travel V p.1 (label V p) p.2 := by
  obtain ⟨a,ha,_⟩ := exists_unique_label hp.1
    (fun z hz => h.regular z (hp.cone_subset h.slope hz))
  rw [show label V p = a from ha.label_eq]
  exact ha

theorem Velocity.chart (h : Velocity R V) (hp : Below R p) :
    Crossing.ChartAt (position V) (label V) p (V p) := (h.travel hp).crossing

theorem Velocity.at_end (h : Velocity R V) (hp : Below R p) :
    ray V p p.1 = p.2 := (h.travel hp).position_eq

theorem Velocity.on_ray (h : Velocity R V) (hp : Below R p)
    {s : ℝ} (hs : s ∈ Icc 0 p.1) :
    Below R (s,ray V p s) ∧ Travel V s (label V p) (ray V p s) := by
  obtain ⟨Y,hy,e,d⟩ := h.travel hp
  have hu : s ∈ uIcc 0 p.1 := by rw [uIcc_of_le hp.1]; exact hs
  have er : ray V p s = Y s := by rw [ray,← e,hy.position_eq hu]
  rw [er]
  refine ⟨hp.cone_subset h.slope ?_,Y,hy.restrict hu,e,rfl⟩
  have mem := hy.cone hp.1 hs
  rw [d] at mem
  exact mem

theorem Velocity.initial (h : Velocity R V) (hp : Below R p) :
    ray V p 0 = label V p := by
  obtain ⟨_,Y,_,e,d⟩ := h.on_ray hp (show (0:ℝ) ∈ Icc 0 p.1 from ⟨le_rfl,hp.1⟩)
  exact d.symm.trans e

theorem Velocity.below (h : Velocity R V) (hp : Below R p)
    {s : ℝ} (hs : s ∈ Icc 0 p.1) : Below R (s,ray V p s) :=
  (h.on_ray hp hs).1

theorem Velocity.constant_label (h : Velocity R V) (hp : Below R p)
    {s : ℝ} (hs : s ∈ Icc 0 p.1) : label V (s,ray V p s) = label V p :=
  (h.on_ray hp hs).2.label_eq

theorem Velocity.ode (h : Velocity R V) (hp : Below R p)
    {s : ℝ} (hs : s ∈ Icc 0 p.1) : HasDerivAt (ray V p) (V (s,ray V p s)) s :=
  (h.on_ray hp hs).2.ode

theorem Velocity.unique (h : Velocity R V) (hp : Below R p)
    (hy : Runs V Y 0 p.1) (inside : ∀ s ∈ Icc 0 p.1, Below R (s,Y s))
    (e : Y p.1 = p.2) : EqOn Y (ray V p) (Icc 0 p.1) := by
  have path : Path V Y p.1 := by
    constructor
    · rw [min_eq_left hp.1,max_eq_right hp.1]; exact hy
    · rw [uIcc_of_le hp.1]
      exact fun s hs => h.regular _ (inside s hs)
  have ht : Travel V p.1 (Y 0) p.2 := ⟨Y,path,rfl,e⟩
  intro s hs
  rw [ray,show label V p = Y 0 from ht.label_eq]
  exact (path.position_eq (s := s) (by rw [uIcc_of_le hp.1]; exact hs)).symm

/-- A one-sided speed band gives a sharp bound on the displacement
from the initial label. -/
theorem Velocity.band (h : Velocity R V) (hp : Below R p)
    {l u : ℝ} (hb : ∀ z, Below R z → V z ∈ Icc l u) :
    p.2 - label V p ∈ Icc (l*p.1) (u*p.1) := by
  rcases hp.1.eq_or_lt with e|lt
  · have he := h.initial hp
    rw [e,h.at_end hp] at he
    rw [← he,← e,sub_self,mul_zero,mul_zero]
    exact ⟨le_rfl,le_rfl⟩
  have hd (s : ℝ) (hs : s ∈ Icc 0 p.1) := h.ode hp hs
  obtain ⟨s,hs,d⟩ := exists_hasDerivAt_eq_slope (ray V p) (fun s => V (s,ray V p s))
    lt (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have b := hb _ (h.below hp (Ioo_subset_Icc_self hs))
  rw [d,h.at_end hp,h.initial hp,sub_zero] at b
  exact ⟨(le_div_iff₀ lt).mp b.1,(div_le_iff₀ lt).mp b.2⟩

theorem cone_mono {q : Point} (hq : q ∈ cone p) : cone q ⊆ cone p := by
  rintro z ⟨hz,he⟩
  exact ⟨⟨hz.1,hz.2.trans hq.1.2⟩,by linarith [hq.2,abs_sub_le z.2 q.2 p.2]⟩

theorem Velocity.path (h : Velocity R V) (hp : Below R p) : Path V (ray V p) p.1 := by
  constructor
  · rw [min_eq_left hp.1,max_eq_right hp.1]
    exact ⟨fun _ hs => (h.ode hp hs).continuousAt.continuousWithinAt,
      fun _ hs => h.ode hp (Ioo_subset_Icc_self hs)⟩
  · rw [uIcc_of_le hp.1]
    exact fun _ hs => h.regular _ (h.below hp hs)

theorem Velocity.cone (h : Velocity R V) (hp : Below R p)
    {s : ℝ} (hs : s ∈ Icc 0 p.1) : (s,ray V p s) ∈ PlaneFlow.cone p := by
  have ha := (h.path hp).cone hp.1 hs
  rwa [h.at_end hp,Prod.mk.eta] at ha

theorem Velocity.ray_smooth (h : Velocity R V) (hp : Below R p)
    {s : ℝ} (hs : s ∈ Icc 0 p.1) : ContDiffAt ℝ ∞ (ray V p) s :=
  (h.on_ray hp hs).2.smooth.comp s (contDiffAt_id.prodMk contDiffAt_const)

theorem Velocity.initial_slice (h : Velocity R V) (hx : 0 < R x) :
    Travel V 0 x x := by
  have h0 : Below R (0,x) := ⟨le_rfl,hx⟩
  have e : label V (0,x) = x := (h.initial h0).symm.trans (h.at_end h0)
  simpa only [e] using h.travel h0

theorem Velocity.initial_spacing (h : Velocity R V) (hx : 0 < R x) :
    fderiv ℝ (position V) (0,x) (0,1) = 1 := by
  simp [(h.initial_slice hx).spacing,jac,primitive]

end
end MHDFourCusp.PlaneFlow

