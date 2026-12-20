import TerminalAtlas

/-!
# The complete terminal surface of a closed amplitude chart

The top is the graph of a function of the transverse position. The incoming
clock is physical time minus this function. All spatial derivatives below
are physical derivatives at fixed physical time. In particular the transverse
derivative is not the derivative at fixed incoming clock.

The analytic input is a regular amplitude chart up to this graph, with
positive spacing before the top, spacing arbitrarily small on every fiber,
and uniform first derivative control in the chart and in the regular exterior.
There is no assumption of a singularity, a selected contact, or a trace.
The construction of such a chart for the PDE is a separate question.
-/
namespace Cusp.FullAtlas

open Set Filter Asymptotics Cartesian Chain TerminalUpgrade
open scoped Topology

noncomputable section

abbrev Y (n : ℕ) := Fin n → ℝ
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def transverse (p : Space n) : Y n := fun i => p (some i.succ)

def liftY (y : Y n) : Space n := fun
  | none => 0
  | some i => Fin.cases 0 y i

def event (t x : ℝ) (y : Y n) : Space n :=
  t • e none + x • e (some 0) + liftY y

@[simp] theorem time_event (t x : ℝ) (y : Y n) :
    time n (event t x y) = t := by
  simp [event,Cartesian.time,Cartesian.e,liftY]

@[simp] theorem long_event (t x : ℝ) (y : Y n) :
    Cartesian.longitudinal n (event t x y) = x := by
  simp [event,Cartesian.longitudinal,Cartesian.e,liftY]

@[simp] theorem transverse_event (t x : ℝ) (y : Y n) :
    transverse (event t x y) = y := by
  ext i
  simp [event,transverse,Cartesian.e,liftY]

@[simp] theorem event_coordinates (p : Space n) :
    event (time n p) (Cartesian.longitudinal n p) (transverse p) = p := by
  ext j
  cases j with
  | none => exact time_event _ _ _
  | some i =>
    cases i using Fin.cases with
    | zero => exact long_event _ _ _
    | succ i => exact congrFun (transverse_event _ _ _) i

theorem continuous_transverse : Continuous (transverse (n := n)) :=
  continuous_pi fun i => continuous_apply (some i.succ)

theorem continuous_liftY : Continuous (liftY (n := n)) := by
  apply continuous_pi
  intro i
  cases i with
  | none => exact continuous_const
  | some i =>
    cases i using Fin.cases with
    | zero => exact continuous_const
    | succ i => exact continuous_apply _

theorem continuous_event {X : Type*} [TopologicalSpace X]
    {t x : X → ℝ} {y : X → Y n} (ht : Continuous t) (hx : Continuous x)
    (hy : Continuous y) : Continuous (fun p => event (t p) (x p) (y p)) :=
  ((ht.smul continuous_const).add (hx.smul continuous_const)).add (continuous_liftY.comp hy)

theorem liftY_step (y : Y n) (i : Fin n) (h : ℝ) :
    liftY (y + h • (Pi.single i 1 : Y n)) = liftY y + h • e (some i.succ) := by
  ext j
  cases j with
  | none => simp [liftY,e]
  | some j =>
    cases j using Fin.cases with
    | zero => simp [liftY,e]
    | succ j =>
      by_cases hj : j = i
      · subst j; simp [liftY,e]
      · have hij : (some j.succ : Index n) ≠ some i.succ :=
          fun h => hj (Fin.succ_injective n (Option.some.inj h))
        simp [liftY,e,Pi.single_eq_of_ne hj,Pi.single_eq_of_ne hij]

/-- Incoming time vanishes on the entire variable top. -/
def clock (T : Y n → ℝ) (p : Space n) : ℝ := time n p - T (transverse p)

@[simp] theorem clock_event (T : Y n → ℝ) (t x : ℝ) (y : Y n) :
    clock T (event t x y) = t - T y := by simp [clock]

theorem continuous_clock {T : Y n → ℝ} (hT : Continuous T) :
    Continuous (clock T) := (time n).continuous.sub (hT.comp continuous_transverse)

/-- All jets in P and Q are in the amplitude variable. Continuous extensions
outside the closed time-label strip can be obtained by clamping. K and W are
bounded first transverse derivatives at fixed physical time. -/
structure Chart (U : Space n → E) (T : Y n → ℝ) where
  R : ℝ
  d : ℝ
  C : ℝ
  rad : 0 < R
  depth : 0 < d
  bound : 0 < C
  top : Continuous T
  P : ℕ → ℝ → Y n → ℝ → ℝ
  Q : ℕ → ℝ → Y n → ℝ → E
  ℓ : E →L[ℝ] ℝ
  ref : E
  cP : ∀ j ≤ 4, Continuous (fun z : ℝ × Y n × ℝ => P j z.1 z.2.1 z.2.2)
  cQ : ∀ j ≤ 2, Continuous (fun z : ℝ × Y n × ℝ => Q j z.1 z.2.1 z.2.2)
  pjet : ∀ j < 4, ∀ y t, t ∈ Icc (T y-d) (T y) → ∀ a ∈ Ioo (-R) R,
    HasDerivAt (P j t y) (P (j+1) t y a) a
  qjet : ∀ j < 2, ∀ y t, t ∈ Icc (T y-d) (T y) → ∀ a ∈ Ioo (-R) R,
    HasDerivAt (Q j t y) (Q (j+1) t y a) a
  amplitude : ∀ y t, t ∈ Icc (T y-d) (T y) → ∀ a ∈ Ioo (-R) R,
    ℓ (Q 0 t y a - ref) = a
  positive : ∀ y t, t ∈ Ico (T y-d) (T y) → ∀ a ∈ Icc (-R) R, 0 < P 1 t y a
  approach : ∀ y (ε : ℝ), 0 < ε → ∃ t ∈ Ioo (T y-d) (T y), ∃ a ∈ Icc (-R) R,
    P 1 t y a < ε
  edges : ∀ y, 0 < P 1 (T y) y (-R) ∧ 0 < P 1 (T y) y R
  curvature : ∀ y, ∀ a ∈ Ioo (-R) R, 0 < P 3 (T y) y a
  actual : ∀ y t, t ∈ Ioo (T y-d) (T y) → ∀ a ∈ Ioo (-R) R,
    U (event t (P 0 t y a) y) = Q 0 t y a
  regular : ∀ y t, t ∈ Ioo (T y-d) (T y) → ∀ a ∈ Ioo (-R) R,
    DifferentiableAt ℝ U (event t (P 0 t y a) y)
  first : ∀ y t, t ∈ Ioo (T y-d) (T y) → ∀ a ∈ Ioo (-R) R,
    P 1 t y a ≤ C ∧ ‖Q 1 t y a‖ ≤ C ∧
    ∀ i : Fin n, ∃ (K : ℝ) (W : E), |K| ≤ C ∧ ‖W‖ ≤ C ∧
      HasDerivAt (fun h : ℝ => P 0 t (y + h • (Pi.single i 1 : Y n)) a) K 0 ∧
      HasDerivAt (fun h : ℝ => Q 0 t (y + h • (Pi.single i 1 : Y n)) a) W 0
  exterior : ∀ p, clock T p ∈ Ioo (-d) 0 →
    (∀ a ∈ Ioo (-R) R, P 0 (time n p) (transverse p) a ≠ Cartesian.longitudinal n p) →
    spatialGradSize U p ≤ C

namespace Chart
variable {U : Space n → E} {T : Y n → ℝ} (g : Chart U T)

theorem topMem (y : Y n) : T y ∈ Icc (T y-g.d) (T y) :=
  ⟨sub_le_self _ g.depth.le,le_rfl⟩

theorem nonnegative (y : Y n) (a : ℝ) (ha : a ∈ Icc (-g.R) g.R) :
    0 ≤ g.P 1 (T y) y a := by
  have c : Continuous (fun t => g.P 1 t y a) :=
    (g.cP 1 (by decide)).comp (continuous_id.prodMk (continuous_const (y := (y,a))))
  exact ge_of_tendsto (c.continuousAt.continuousWithinAt (s := Iio (T y)))
    (Eventually.mono (show ∀ᶠ t in 𝓝[<] (T y), t ∈ Ioo (T y-g.d) (T y) from Ioo_mem_nhdsLT (sub_lt_self _ g.depth)) fun t ht =>
      (g.positive y t (Ioo_subset_Ico_self ht) a ha).le)

theorem exists_zero (y : Y n) :
    ∃ a ∈ Ioo (-g.R) g.R, g.P 1 (T y) y a = 0 := by
  let S := Icc (T y-g.d) (T y) ×ˢ Icc (-g.R) g.R
  have cp : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have p : Continuous (fun z : ℝ × ℝ => g.P 1 z.1 y z.2) :=
    (g.cP 1 (by decide)).comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
  have rin := neg_lt_self g.rad
  obtain ⟨⟨t,a⟩,⟨ht,ha⟩,hm⟩ := cp.exists_isMinOn
    (show S.Nonempty from ⟨(T y,-g.R),g.topMem y,le_rfl,rin.le⟩) p.continuousOn
  change t ∈ Icc (T y-g.d) (T y) at ht
  change a ∈ Icc (-g.R) g.R at ha
  have le : g.P 1 t y a ≤ 0 := by
    by_contra! h
    obtain ⟨v,hv,b,hb,hlt⟩ := g.approach y _ h
    exact not_lt_of_ge (hm (show (v,b) ∈ S from ⟨Ioo_subset_Icc_self hv,hb⟩)) hlt
  rcases ht.2.eq_or_lt with rfl | h
  · have eq := le.antisymm (g.nonnegative y a ha)
    refine ⟨a,⟨?_,?_⟩,eq⟩
    · exact ha.1.lt_of_ne fun e => (g.edges y).1.ne' (e.symm ▸ eq)
    · exact ha.2.lt_of_ne fun e => (g.edges y).2.ne' (e ▸ eq)
  · exact (not_lt_of_ge le (g.positive y t ⟨ht.1,h⟩ a ha)).elim

theorem zero_derivative (y : Y n) (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R)
    (hz : g.P 1 (T y) y a = 0) : g.P 2 (T y) y a = 0 := by
  have hmin : IsLocalMin (g.P 1 (T y) y) a := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    simpa only [hz] using g.nonnegative y b (Ioo_subset_Icc_self hb)
  exact hmin.hasDerivAt_eq_zero (g.pjet 1 (by decide) y _ (g.topMem y) a ha)

def center (y : Y n) := (g.exists_zero y).choose

theorem inside (y : Y n) : g.center y ∈ Ioo (-g.R) g.R :=
  (g.exists_zero y).choose_spec.1

theorem zero (y : Y n) : g.P 1 (T y) y (g.center y) = 0 :=
  (g.exists_zero y).choose_spec.2

theorem unique (y : Y n) (a : ℝ) (ha : a ∈ Icc (-g.R) g.R)
    (hz : g.P 1 (T y) y a = 0) : a = g.center y := by
  have hi : a ∈ Ioo (-g.R) g.R :=
    ⟨ha.1.lt_of_ne fun h => (g.edges y).1.ne' (h.symm ▸ hz),
     ha.2.lt_of_ne fun h => (g.edges y).2.ne' (h ▸ hz)⟩
  have hm : StrictMonoOn (g.P 2 (T y) y) (Ioo (-g.R) g.R) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => (g.pjet 2 (by decide) y _ (g.topMem y) x hx).continuousAt.continuousWithinAt)
    intro x hx
    rw [(g.pjet 2 (by decide) y _ (g.topMem y) x (interior_subset hx)).deriv]
    exact g.curvature y x (interior_subset hx)
  exact hm.injOn hi (g.inside y)
    ((g.zero_derivative y a hi hz).trans
      (g.zero_derivative y _ (g.inside y) (g.zero y)).symm)

theorem continuous_center : Continuous g.center := by
  let I := Icc (-g.R) g.R
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let f := fun z : Y n × I => g.P 1 (T z.1) z.1 z.2
  have cf : Continuous f := (g.cP 1 (by decide)).comp
    ((g.top.comp continuous_fst).prodMk (continuous_fst.prodMk continuous_snd.subtype_val))
  apply continuous_iff_isClosed.mpr
  intro S hS
  have eq : g.center ⁻¹' S = Prod.fst '' {z : Y n × I | f z = 0 ∧ (z.2:ℝ) ∈ S} := by
    ext y
    constructor
    · intro h
      exact ⟨(y,⟨g.center y,Ioo_subset_Icc_self (g.inside y)⟩),⟨g.zero y,h⟩,rfl⟩
    · rintro ⟨⟨y,a⟩,⟨hz,hs⟩,rfl⟩
      change g.center y ∈ S
      rwa [← g.unique y a a.prop hz]
  rw [eq]
  exact isClosedMap_fst_of_compactSpace _ ((isClosed_eq cf continuous_const).inter
    (hS.preimage continuous_snd.subtype_val))

def location (y : Y n) : ℝ := g.P 0 (T y) y (g.center y)

def contact (y : Y n) : Space n := event (T y) (g.location y) y

theorem continuous_location : Continuous g.location :=
  (g.cP 0 (by decide)).comp (g.top.prodMk (continuous_id.prodMk g.continuous_center))

theorem continuous_contact : Continuous g.contact :=
  continuous_event g.top g.continuous_location continuous_id

theorem embedding : Topology.IsEmbedding g.contact :=
  (show Function.LeftInverse transverse g.contact from
    fun y => transverse_event (T y) (g.location y) y).isEmbedding continuous_transverse g.continuous_contact


theorem normalization (y : Y n) (t : ℝ) (ht : t ∈ Icc (T y-g.d) (T y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    g.ℓ (g.Q 1 t y a) = 1 := by
  have h := g.ℓ.hasFDerivAt.comp_hasDerivAt a
    ((g.qjet 0 (by decide) y t ht a ha).sub_const g.ref)
  exact h.unique ((hasDerivAt_id' a).congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact g.amplitude y t ht b hb))

theorem amplitude_nonzero (y : Y n) :
    g.Q 1 (T y) y (g.center y) ≠ 0 := by
  intro he
  have h := g.normalization y _ (g.topMem y) _ (g.inside y)
  rw [he,map_zero] at h
  exact zero_ne_one h

private theorem uniform_fiber {F : Type} [MetricSpace F]
    (f : ℝ → Y n → ℝ → F) (hf : Continuous (fun z : ℝ × Y n × ℝ => f z.1 z.2.1 z.2.2))
    (y : Y n) (t r : ℝ) :
    TendstoUniformlyOn (fun s a => f s y a) (f t y) (𝓝[<] t) (Ioo (-r) r) := by
  let S := Icc (-r) r
  letI : CompactSpace S := isCompact_iff_compactSpace.mp isCompact_Icc
  let F' := fun z : Icc (t-1) t × S => f z.1 y z.2
  have hc : Continuous F' := hf.comp
    (continuous_fst.subtype_val.prodMk (continuous_const.prodMk continuous_snd.subtype_val))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := uniform_left_trace_of_closed_chart (sub_lt_self t one_pos)
    (le_refl t) F' hc ε hε
  filter_upwards [Ioo_mem_nhdsLT (sub_lt_self t hδ)] with s hs a ha
  rw [dist_comm]
  exact (h s hs).choose_spec (⟨a,Ioo_subset_Icc_self ha⟩ : S)

theorem monotone (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T y-g.d) (T y)) :
    MonotoneOn (g.P 0 t y) (Ioo (-g.R) g.R) := by
  apply StrictMonoOn.monotoneOn
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun a ha => (g.pjet 0 (by decide) y t (Ioo_subset_Icc_self ht) a ha).continuousAt.continuousWithinAt)
  intro a ha
  rw [(g.pjet 0 (by decide) y t (Ioo_subset_Icc_self ht) a (interior_subset ha)).deriv]
  exact g.positive y t (Ioo_subset_Ico_self ht) a (Ioo_subset_Icc_self (interior_subset ha))

/-- The trace is at a fixed physical position. The approach is from below
at the time of this transverse position, which can exceed the first time. -/
theorem trace (y : Y n) :
    ∃ H : ℝ → E,
      (∀ᶠ h in 𝓝 (0:ℝ),
        Tendsto (fun t => U (event t (g.location y+h) y)) (𝓝[<] (T y)) (𝓝 (H h))) ∧
      (fun h => H h - g.Q 0 (T y) y (g.center y) -
        signedCbrt h • (signedCbrt (6 / g.P 3 (T y) y (g.center y)) •
          g.Q 1 (T y) y (g.center y))) =O[𝓝 0] (fun h => |h| ^ (2/3 : ℝ)) := by
  have near : ∀ᶠ t in 𝓝[<] (T y), t ∈ Ioo (T y-g.d) (T y) :=
    Ioo_mem_nhdsLT (sub_lt_self _ g.depth)
  exact exact_cusp_left_trace isOpen_Ioo (convex_Ioo _ _) (g.inside y)
    (P := fun j => g.P j (T y) y) (U := fun j => g.Q j (T y) y)
    (fun j hj => ((g.cP j hj).comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))).continuousOn)
    (fun j hj => g.pjet j hj y _ (g.topMem y))
    (fun j hj => ((g.cQ j hj).comp (continuous_const.prodMk
      (continuous_const.prodMk continuous_id))).continuousOn)
    (fun j hj => g.qjet j hj y _ (g.topMem y))
    (fun a ha => g.nonnegative y a (Ioo_subset_Icc_self ha)) (g.zero y)
    (g.curvature y _ (g.inside y))
    (Φ := fun t => g.P 0 t y) (ST := fun t => g.Q 0 t y)
    (V := fun t x => U (event t x y))
    (uniform_fiber _ (g.cP 0 (by decide)) y _ _)
    (uniform_fiber _ (g.cQ 0 (by decide)) y _ _)
    (near.mono fun t ht => g.monotone y t ht)
    (near.mono fun t ht a ha => (g.pjet 0 (by decide) y t
      (Ioo_subset_Icc_self ht) a ha).continuousAt.continuousWithinAt)
    (near.mono fun t ht => g.actual y t ht)

/-- The graph relation supplies the physical axial derivative by the chain rule. -/
theorem axial (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T y-g.d) (T y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    g.P 1 t y a • directional e (some 0) U (event t (g.P 0 t y a) y) = g.Q 1 t y a := by
  have hh : HasDerivAt (fun b => event t (g.P 0 t y b) y)
      (g.P 1 t y a • e (some 0)) a :=
    (((g.pjet 0 (by decide) y t (Ioo_subset_Icc_self ht) a ha).smul_const
      (e (n := n) (some 0))).const_add (t • e none)).add_const (liftY y)
  have hu := (g.regular y t ht a ha).hasFDerivAt.comp_hasDerivAt a hh
  rw [map_smul] at hu
  exact hu.unique ((g.qjet 0 (by decide) y t (Ioo_subset_Icc_self ht) a ha).congr_of_eventuallyEq (by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with b hb
    exact g.actual y t ht b hb))

theorem lateral (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T y-g.d) (T y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) (i : Fin n) :
    ∃ (K : ℝ) (W : E), |K| ≤ g.C ∧ ‖W‖ ≤ g.C ∧
      directional e (some i.succ) U (event t (g.P 0 t y a) y) +
        K • directional e (some 0) U (event t (g.P 0 t y a) y) = W := by
  obtain ⟨K,W,hK,hW,hp,hq⟩ := (g.first y t ht a ha).2.2 i
  refine ⟨K,W,hK,hW,?_⟩
  let w := fun h : ℝ => y + h • (Pi.single i 1 : Y n)
  have w0 : w 0 = y := by simp [w]
  have cw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hw : ∀ᶠ h in 𝓝 (0:ℝ), t ∈ Ioo (T (w h)-g.d) (T (w h)) := by
    have hi : T (w 0) ∈ Ioo t (t+g.d) := by
      rw [w0]; exact ⟨ht.2,by linarith only [ht.1]⟩
    filter_upwards [(g.top.comp cw).continuousAt.eventually (isOpen_Ioo.mem_nhds hi)] with h hh
    change T (w h) ∈ Ioo t (t+g.d) at hh
    exact ⟨by linarith only [hh.2],hh.1⟩
  have hL : HasDerivAt (fun h => liftY (w h)) (e (some i.succ)) 0 := by
    simp only [w,liftY_step]
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (e (some i.succ))).const_add (liftY y)
  have hg : HasDerivAt (fun h => event t (g.P 0 t (w h) a) (w h))
      (K • e (some 0) + e (some i.succ)) 0 :=
    ((hp.smul_const (e (n := n) (some 0))).const_add (t • e none)).add hL
  have hu := (g.regular y t ht a ha).hasFDerivAt.comp_hasDerivAt_of_eq 0 hg (by rw [w0])
  rw [map_add,map_smul,add_comm] at hu
  exact hu.unique (hq.congr_of_eventuallyEq (by
    filter_upwards [hw] with h hh
    exact g.actual (w h) t hh a ha))


theorem scaled_axial (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T y-g.d) (T y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    g.P 1 t y a * ‖directional e (some 0) U (event t (g.P 0 t y a) y)‖ =
      ‖g.Q 1 t y a‖ := by
  have hp := g.positive y t (Ioo_subset_Ico_self ht) a (Ioo_subset_Icc_self ha)
  rw [← g.axial y t ht a ha,norm_smul,Real.norm_eq_abs,abs_of_pos hp]

def budget : ℝ := (n+1 : ℕ) * (g.C + 2*g.C*g.C)

theorem gradient_bound (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T y-g.d) (T y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    g.P 1 t y a * spatialGradSize U (event t (g.P 0 t y a) y) ≤ g.budget := by
  let p := event t (g.P 0 t y a) y
  let dx := directional e (some 0) U p
  let J := g.P 1 t y a
  have hp : 0 < J := g.positive y t (Ioo_subset_Ico_self ht) a (Ioo_subset_Icc_self ha)
  have hc := g.bound
  have hj : J ≤ g.C := (g.first y t ht a ha).1
  have hd : J * ‖dx‖ ≤ g.C := (g.scaled_axial y t ht a ha).trans_le (g.first y t ht a ha).2.1
  have each (j : Fin (n+1)) :
      J * ‖directional e (some j) U p‖ ≤ g.C + 2*g.C*g.C := by
    cases j using Fin.cases with
    | zero => exact hd.trans (le_add_of_nonneg_right (by positivity))
    | succ i =>
      obtain ⟨K,W,hK,hW,he⟩ := g.lateral y t ht a ha i
      change directional e (some i.succ) U p + K • dx = W at he
      rw [eq_sub_of_add_eq he]
      apply (mul_le_mul_of_nonneg_left (norm_sub_le W (K • dx)) hp.le).trans
      rw [norm_smul,Real.norm_eq_abs,mul_add,mul_left_comm J |K|]
      have hl := mul_le_mul hj hW (norm_nonneg _) hc.le
      have hr := mul_le_mul hK hd (mul_nonneg hp.le (norm_nonneg _)) hc.le
      linarith only [hl,hr,hc]
  rw [spatialGradSize,Finset.mul_sum]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ => each j)).trans_eq (by
    simp [budget,mul_add])

def path (y : Y n) (t : ℝ) := event t (g.P 0 t y (g.center y)) y

theorem path_limit (y : Y n) :
    Tendsto (g.path y) (𝓝[<] (T y)) (𝓝 (g.contact y)) := by
  have cp : Continuous (fun t => g.P 0 t y (g.center y)) :=
    (g.cP 0 (by decide)).comp (continuous_id.prodMk (continuous_const (y := (y,g.center y))))
  have hc : Continuous (g.path y) := continuous_event continuous_id cp continuous_const
  exact hc.continuousAt.continuousWithinAt

theorem path_blowup (y : Y n) :
    Tendsto (fun t => ‖directional e (some 0) U (g.path y t)‖) (𝓝[<] (T y)) atTop := by
  have cp : Continuous (fun t => g.P 1 t y (g.center y)) :=
    (g.cP 1 (by decide)).comp (continuous_id.prodMk (continuous_const (y := (y,g.center y))))
  have near : ∀ᶠ t in 𝓝[<] (T y), t ∈ Ioo (T y-g.d) (T y) :=
    Ioo_mem_nhdsLT (sub_lt_self _ g.depth)
  apply tendsto_atTop.2
  intro B
  have hsmall : ∀ᶠ t in 𝓝[<] (T y), ‖g.ℓ‖ * (g.P 1 t y (g.center y) * B) < 1 := by
    have hc : Continuous (fun t => ‖g.ℓ‖ * (g.P 1 t y (g.center y) * B)) :=
      continuous_const.mul (cp.mul continuous_const)
    exact hc.continuousAt.continuousWithinAt.eventually
      (Iio_mem_nhds (by simp [g.zero y] :
        ‖g.ℓ‖ * (g.P 1 (T y) y (g.center y) * B) < 1))
  filter_upwards [near,hsmall] with t ht hb
  have low := g.ℓ.le_opNorm (g.Q 1 t y (g.center y))
  rw [g.normalization y t (Ioo_subset_Icc_self ht) _ (g.inside y),
    norm_one,← g.scaled_axial y t ht _ (g.inside y)] at low
  by_contra! hbe
  have hp := g.positive y t (Ioo_subset_Ico_self ht) _ (Ioo_subset_Icc_self (g.inside y))
  exact not_lt_of_ge (low.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hbe.le hp.le) (norm_nonneg _))) hb

theorem singular (y : Y n) :
    PhysicalGradientSingular (clock T) (spatialGradSize U) 0 (g.contact y) := by
  apply physicalGradientSingular_of_path (g.path_limit y)
  · have c : Tendsto (clock T ∘ g.path y) (𝓝[<] (T y)) (𝓝 0) := by
      have h := ((continuous_clock g.top).continuousAt.tendsto).comp (g.path_limit y)
      simpa only [contact,clock_event,sub_self] using h
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨c,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Function.comp_apply,path,clock_event]
    change t - T y < 0
    exact sub_neg.mpr (show t < T y from ht)
  · apply tendsto_atTop_mono (fun t => spatialGradSize_ge_longitudinal U (g.path y t))
    exact g.path_blowup y


/-- Pull back a unit transverse neighborhood of a point to a *compact*
part of the incoming strip. A point outside the contact image has a
strictly positive lower bound there for spacing plus physical distance. -/
theorem separation (p : Space n) (hoff : p ∉ range g.contact) :
    ∃ η > 0, ∀ y : Y n, dist y (transverse p) ≤ 1 →
      ∀ t ∈ Icc (T y-g.d) (T y), ∀ a ∈ Icc (-g.R) g.R,
        η ≤ g.P 1 t y a + dist (event t (g.P 0 t y a) y) p := by
  let S := Icc (-g.d) (0:ℝ) ×ˢ Metric.closedBall (transverse p) 1 ×ˢ Icc (-g.R) g.R
  have cp : IsCompact S := isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_Icc)
  have hn : S.Nonempty := ⟨(0,transverse p,0),
    ⟨neg_nonpos.mpr g.depth.le,le_rfl⟩,Metric.mem_closedBall_self zero_le_one,
    neg_nonpos.mpr g.rad.le,g.rad.le⟩
  let zt := fun z : ℝ × Y n × ℝ => T z.2.1 + z.1
  let arg := fun z : ℝ × Y n × ℝ => (zt z,z.2)
  let F := fun z : ℝ × Y n × ℝ =>
    g.P 1 (zt z) z.2.1 z.2.2 + dist (event (zt z) (g.P 0 (zt z) z.2.1 z.2.2) z.2.1) p
  have ct : Continuous zt := (g.top.comp continuous_snd.fst).add continuous_fst
  have ca : Continuous arg := ct.prodMk continuous_snd
  have cf : Continuous F := ((g.cP 1 (by decide)).comp ca).add
    ((continuous_event ct ((g.cP 0 (by decide)).comp ca)
      continuous_snd.fst).dist continuous_const)
  have pos : ∀ z ∈ S, 0 < F z := by
    rintro ⟨s,y,a⟩ ⟨hs,_,ha⟩
    change s ∈ Icc (-g.d) 0 at hs
    change a ∈ Icc (-g.R) g.R at ha
    change 0 < g.P 1 (T y+s) y a + dist (event (T y+s) (g.P 0 (T y+s) y a) y) p
    rcases hs.2.eq_or_lt with h|h
    · rw [h,add_zero]
      rcases (g.nonnegative y a ha).eq_or_lt with he|he
      · rw [← he,zero_add]
        apply dist_pos.mpr
        rw [g.unique y a ha he.symm]
        exact fun he' => hoff ⟨y,he'⟩
      · exact add_pos_of_pos_of_nonneg he dist_nonneg
    · exact add_pos_of_pos_of_nonneg
        (g.positive y _ ⟨by linarith only [hs.1],by linarith only [h]⟩ a ha) dist_nonneg
  obtain ⟨z,hz,hm⟩ := cp.exists_isMinOn hn cf.continuousOn
  refine ⟨F z,pos z hz,?_⟩
  intro y hy t ht a ha
  have hi : (t-T y,y,a) ∈ S :=
    ⟨⟨by change -g.d ≤ t-T y; linarith only [ht.1],sub_nonpos.mpr ht.2⟩,
      Metric.mem_closedBall.mpr hy,ha⟩
  have h : F z ≤ F (t-T y,y,a) := hm hi
  simpa only [F,zt,add_sub_cancel] using h

theorem all_singular (p : Space n) :
    PhysicalGradientSingular (clock T) (spatialGradSize U) 0 p ↔ p ∈ range g.contact := by
  constructor
  · intro hs
    by_contra hoff
    obtain ⟨η,hη,sep⟩ := g.separation p hoff
    obtain ⟨z,hz,hd,hg⟩ := hs (min 1 (η/2)) (by positivity) g.d g.depth
      (max g.C (g.budget / (η/2)))
    rw [zero_sub] at hd
    have hclose := hz.trans_le (min_le_right _ _)
    have hy : dist (transverse z) (transverse p) ≤ 1 :=
      ((dist_pi_lt_iff one_pos).mpr fun i : Fin n =>
        (dist_pi_lt_iff one_pos).mp (hz.trans_le (min_le_left _ _)) (some i.succ)).le
    have ht : time n z ∈ Ioo (T (transverse z)-g.d) (T (transverse z)) := by
      unfold clock at hd
      exact ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
    by_cases he : ∀ a ∈ Ioo (-g.R) g.R,
        g.P 0 (time n z) (transverse z) a ≠ Cartesian.longitudinal n z
    · exact not_lt_of_ge ((g.exterior z hd he).trans (le_max_left _ _)) hg
    push_neg at he
    obtain ⟨a,ha,eq⟩ := he
    have lo := sep _ hy _ (Ioo_subset_Icc_self ht) a (Ioo_subset_Icc_self ha)
    have up := g.gradient_bound _ _ ht a ha
    rw [eq,event_coordinates] at lo up
    have lower : η/2 ≤ g.P 1 (time n z) (transverse z) a := by
      linarith only [lo,hclose]
    have nn : 0 ≤ spatialGradSize U z := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hb : spatialGradSize U z ≤ g.budget / (η/2) := by
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right lower nn).trans up
    exact not_lt_of_ge (hb.trans (le_max_right _ _)) hg
  · rintro ⟨y,rfl⟩
    exact g.singular y

theorem fiber_iff (x : ℝ) (y : Y n) :
    PhysicalGradientSingular (clock T) (spatialGradSize U) 0 (event (T y) x y) ↔
      x = g.location y := by
  rw [g.all_singular]
  constructor
  · rintro ⟨z,hz⟩
    have he : z = y := by simpa only [contact,transverse_event] using congrArg transverse hz
    subst z
    simpa only [contact,long_event] using congrArg (Cartesian.longitudinal n) hz.symm
  · rintro rfl
    exact ⟨y,rfl⟩

/-- The entire singular set of the incoming domain, with the actual physical
gradient, a blow-up path and a signed trace at *every* transverse position.
All conclusions refer to the same physical field. -/
theorem full_cusp_atlas :
    Topology.IsEmbedding g.contact ∧
    (∀ p, PhysicalGradientSingular (clock T) (spatialGradSize U) 0 p ↔
      p ∈ range g.contact) ∧
    ∀ y, (∀ x, PhysicalGradientSingular (clock T) (spatialGradSize U) 0
        (event (T y) x y) ↔ x = g.location y) ∧
      g.center y ∈ Ioo (-g.R) g.R ∧
      (∀ a ∈ Icc (-g.R) g.R, g.P 1 (T y) y a = 0 ↔ a = g.center y) ∧
      g.P 2 (T y) y (g.center y) = 0 ∧ 0 < g.P 3 (T y) y (g.center y) ∧
      g.Q 1 (T y) y (g.center y) ≠ 0 ∧
      Tendsto (g.path y) (𝓝[<] (T y)) (𝓝 (g.contact y)) ∧
      Tendsto (fun t => ‖directional e (some 0) U (g.path y t)‖) (𝓝[<] (T y)) atTop ∧
      ∃ H : ℝ → E,
        (∀ᶠ h in 𝓝 (0:ℝ),
          Tendsto (fun t => U (event t (g.location y+h) y)) (𝓝[<] (T y)) (𝓝 (H h))) ∧
        (fun h => H h - g.Q 0 (T y) y (g.center y) -
          signedCbrt h • (signedCbrt (6 / g.P 3 (T y) y (g.center y)) •
            g.Q 1 (T y) y (g.center y))) =O[𝓝 0] (fun h => |h| ^ (2/3 : ℝ)) := by
  refine ⟨g.embedding,g.all_singular,fun y => ⟨fun x => g.fiber_iff x y,g.inside y,?_,
    g.zero_derivative y _ (g.inside y) (g.zero y),g.curvature y _ (g.inside y),
    g.amplitude_nonzero y,g.path_limit y,g.path_blowup y,g.trace y⟩⟩
  intro a ha
  exact ⟨g.unique y a ha,fun h => h.symm ▸ g.zero y⟩

end Chart
end
end Cusp.FullAtlas

#print axioms Cusp.FullAtlas.Chart.full_cusp_atlas

