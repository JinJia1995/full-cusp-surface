import FullCuspAtlas
import CartesianSystem

/-!
# Gluing first-time cuts in physical coordinates

Each cut gives the physical state below its own top, together with an
amplitude chart on a common strip of labels. No continuous choice of cut
is required. Equality of the physical solutions on overlaps and a common
position at the entrance determine the position and state jets on the
entire closed overlap. Once every transverse position occurs in a last
slice, the glued graph is continuous up to its top, and is locally one of
the original charts in the interior. The last step uses the clock covering
theorem and the terminal atlas of the glued physical solution.
-/
namespace Cusp.FullAtlas

open Set Filter Cartesian Chain TerminalUpgrade Asymptotics
open scoped Topology

noncomputable section

/-- The analytic data from individual clock cuts in physical time.
This structure imposes no compatibility between distinct cuts. -/
structure Separate (ι : Type) (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  R : ℝ
  b : ℝ
  d : ℝ
  C : ℝ
  rad : 0 < R
  start : 0 < b
  depth : 0 < d
  bound : 0 < C
  H : ι → Y n → ℝ
  U : ι → Space n → E
  P : ι → ℕ → ℝ → Y n → ℝ → ℝ
  Q : ι → ℕ → ℝ → Y n → ℝ → E
  ℓ : E →L[ℝ] ℝ
  ref : E
  high : ∀ i y, b + d ≤ H i y
  slope : ∀ i y z, H i y - H i z ≤ C * dist y z
  cP : ∀ i, ∀ j ≤ 4, Continuous (fun z : ℝ × Y n × ℝ => P i j z.1 z.2.1 z.2.2)
  cQ : ∀ i, ∀ j ≤ 2, Continuous (fun z : ℝ × Y n × ℝ => Q i j z.1 z.2.1 z.2.2)
  lipP : ∀ i, ∀ j ≤ 4, ∀ y, ∀ a ∈ Icc (-R) R,
    ∀ t ∈ Icc b (H i y), ∀ s ∈ Icc b (H i y),
      dist (P i j t y a) (P i j s y a) ≤ C * dist t s
  lipQ : ∀ i, ∀ j ≤ 2, ∀ y, ∀ a ∈ Icc (-R) R,
    ∀ t ∈ Icc b (H i y), ∀ s ∈ Icc b (H i y),
      dist (Q i j t y a) (Q i j s y a) ≤ C * dist t s
  pjet : ∀ i, ∀ j < 4, ∀ y t, t ∈ Icc b (H i y) → ∀ a ∈ Ioo (-R) R,
    HasDerivAt (P i j t y) (P i (j+1) t y a) a
  qjet : ∀ i, ∀ j < 2, ∀ y t, t ∈ Icc b (H i y) → ∀ a ∈ Ioo (-R) R,
    HasDerivAt (Q i j t y) (Q i (j+1) t y a) a
  amplitude : ∀ i y t, t ∈ Icc b (H i y) → ∀ a ∈ Ioo (-R) R,
    ℓ (Q i 0 t y a - ref) = a
  positive : ∀ i y t, t ∈ Ico b (H i y) → ∀ a ∈ Icc (-R) R, 0 < P i 1 t y a
  edges : ∀ i y, 0 < P i 1 (H i y) y (-R) ∧ 0 < P i 1 (H i y) y R
  curvature : ∀ i y, ∀ a ∈ Ioo (-R) R, 0 < P i 3 (H i y) y a
  actual : ∀ i y t, t ∈ Ico b (H i y) → ∀ a ∈ Ioo (-R) R,
    U i (event t (P i 0 t y a) y) = Q i 0 t y a
  regular : ∀ i y t, t ∈ Ioo b (H i y) → ∀ a ∈ Ioo (-R) R,
    DifferentiableAt ℝ (U i) (event t (P i 0 t y a) y)
  first : ∀ i y t, t ∈ Ioo b (H i y) → ∀ a ∈ Ioo (-R) R,
    P i 1 t y a ≤ C ∧ ‖Q i 1 t y a‖ ≤ C ∧
    ∀ k : Fin n, ∃ (K : ℝ) (W : E), |K| ≤ C ∧ ‖W‖ ≤ C ∧
      HasDerivAt (fun h : ℝ => P i 0 t (y + h • (Pi.single k 1 : Y n)) a) K 0 ∧
      HasDerivAt (fun h : ℝ => Q i 0 t (y + h • (Pi.single k 1 : Y n)) a) W 0
  exterior : ∀ i p, time n p ∈ Ioo b (H i (transverse p)) →
    (∀ a ∈ Ioo (-R) R, P i 0 (time n p) (transverse p) a ≠ Cartesian.longitudinal n p) →
    spatialGradSize (U i) p ≤ C
 
/-- Physical comparison supplies the overlap identity. The amplitude
positions are compared at just one common entrance time. -/
structure Cuts (ι : Type) (n : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    extends Separate ι n E where
  overlap : ∀ i j p, 0 ≤ time n p → time n p < H i (transverse p) →
    time n p < H j (transverse p) → U i p = U j p
  entrance : ∀ i j y, ∀ a ∈ Ioo (-R) R, P i 0 b y a = P j 0 b y a

namespace Cuts

variable {ι : Type} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (g : Cuts ι n E)

theorem high' (i : ι) (y : Y n) : g.b < g.H i y :=
  (lt_add_of_pos_right _ g.depth).trans_le (g.high i y)

private theorem continuous_of_slope (f : Y n → ℝ) (C : ℝ)
    (h : ∀ y z, f y - f z ≤ C * dist y z) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun z =>
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (g := fun y => C * dist y z) (fun _ => dist_nonneg) ?_ ?_)
  · intro y
    rw [Real.dist_eq,abs_le]
    have h' := h z y
    rw [dist_comm] at h'
    exact ⟨by dsimp; linarith only [h'],h y z⟩
  · have hc : Continuous (fun y => C * dist y z) :=
      continuous_const.mul (continuous_id.dist continuous_const)
    simpa only [dist_self,mul_zero] using (hc.continuousAt (x := z)).tendsto

theorem cH (i : ι) : Continuous (g.H i) :=
  continuous_of_slope _ _ (g.slope i)

theorem nonnegative (i : ι) (y : Y n) (a : ℝ) (ha : a ∈ Icc (-g.R) g.R) :
    0 ≤ g.P i 1 (g.H i y) y a := by
  have c : Continuous (fun t => g.P i 1 t y a) :=
    (g.cP i 1 (by decide)).comp (continuous_id.prodMk (continuous_const (y := (y,a))))
  have ev : ∀ᶠ t in 𝓝[<] (g.H i y), t ∈ Ioo g.b (g.H i y) := Ioo_mem_nhdsLT (g.high' i y)
  exact ge_of_tendsto (c.continuousAt.continuousWithinAt (s := Iio (g.H i y)))
    (ev.mono fun t ht => (g.positive i y t (Ioo_subset_Ico_self ht) a ha).le)

theorem strict (i : ι) (y : Y n) (t : ℝ) (ht : t ∈ Ico g.b (g.H i y)) :
    StrictMonoOn (g.P i 0 t y) (Ioo (-g.R) g.R) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun a ha => (g.pjet i 0 (by decide) y t (Ico_subset_Icc_self ht)
      a ha).continuousAt.continuousWithinAt)
  intro a ha
  rw [(g.pjet i 0 (by decide) y t (Ico_subset_Icc_self ht) a (interior_subset ha)).deriv]
  exact g.positive i y t ht a (Ioo_subset_Icc_self (interior_subset ha))

/-- Agreement propagates in time because an amplitude strictly between
the two neighboring positions is uniquely recovered from the field. -/
theorem position_eq (i j : ι) (y : Y n) (t : ℝ) (hi : t ∈ Ico g.b (g.H i y))
    (hj : t ∈ Ico g.b (g.H j y)) (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    g.P i 0 t y a = g.P j 0 t y a := by
  obtain ⟨l,hl,la⟩ := exists_between ha.1
  obtain ⟨r,ar,hr⟩ := exists_between ha.2
  have hl' : l ∈ Ioo (-g.R) g.R := ⟨hl,la.trans ha.2⟩
  have hr' : r ∈ Ioo (-g.R) g.R := ⟨ha.1.trans ar,hr⟩
  let S := Icc g.b t
  let B := {v | g.P j 0 v y l < g.P i 0 v y a ∧ g.P i 0 v y a < g.P j 0 v y r}
  let D := {v | g.P i 0 v y a ≠ g.P j 0 v y a}
  have ci (i : ι) (a : ℝ) : Continuous (fun v => g.P i 0 v y a) :=
    (g.cP i 0 (by decide)).comp (continuous_id.prodMk (continuous_const (y := (y,a))))
  have hB : IsOpen B := (isOpen_lt (ci j l) (ci i a)).inter (isOpen_lt (ci i a) (ci j r))
  have hD : IsOpen D := isOpen_ne_fun (ci i a) (ci j a)
  have same (v : ℝ) (hv : v ∈ S) (h : g.P i 0 v y a = g.P j 0 v y a) : v ∈ B := by
    have m := g.strict j y v ⟨hv.1,hv.2.trans_lt hj.2⟩
    exact ⟨(m hl' ha la).trans_eq h.symm,h.trans_lt (m ha hr' ar)⟩
  have sub : S ⊆ B ∪ D := by
    intro v hv
    by_cases h : g.P i 0 v y a = g.P j 0 v y a
    · exact Or.inl (same v hv h)
    · exact Or.inr h
  have begin' : (S ∩ B).Nonempty :=
    ⟨g.b,⟨le_rfl,hi.1⟩,same _ ⟨le_rfl,hi.1⟩ (g.entrance i j y a ha)⟩
  by_contra h
  obtain ⟨v,hv,⟨hL,hR⟩,ne⟩ := isPreconnected_Icc B D hB hD sub begin' ⟨t,⟨hi.1,le_rfl⟩,h⟩
  have hvi : v ∈ Ico g.b (g.H i y) := ⟨hv.1,hv.2.trans_lt hi.2⟩
  have hvj : v ∈ Ico g.b (g.H j y) := ⟨hv.1,hv.2.trans_lt hj.2⟩
  have between (u : ℝ) (hu : u ∈ Icc l r) : u ∈ Ioo (-g.R) g.R :=
    ⟨hl.trans_le hu.1,hu.2.trans_lt hr⟩
  have hc : ContinuousOn (g.P j 0 v y) (Icc l r) :=
    fun u hu => (g.pjet j 0 (by decide) y v (Ico_subset_Icc_self hvj)
      u (between u hu)).continuousAt.continuousWithinAt
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc (la.trans ar).le hc
    (show g.P i 0 v y a ∈ Icc (g.P j 0 v y l) (g.P j 0 v y r) from ⟨hL.le,hR.le⟩)
  have hU := g.overlap i j (event v (g.P i 0 v y a) y)
    (by rw [time_event]; exact g.start.le.trans hv.1)
    (by rw [time_event,transverse_event]; exact hvi.2)
    (by rw [time_event,transverse_event]; exact hvj.2)
  have hu' := between u hu
  have hq : g.Q i 0 v y a = g.Q j 0 v y u := by
    rw [← g.actual i y v hvi a ha,← g.actual j y v hvj u hu',he]
    exact hU
  have heq : a = u := by
    have hℓ := g.amplitude i y v (Ico_subset_Icc_self hvi) a ha
    rw [hq,g.amplitude j y v (Ico_subset_Icc_self hvj) u hu'] at hℓ
    exact hℓ.symm
  subst u
  exact ne he.symm

private theorem jets_agree {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {b R H : ℝ} (hR : 0 < R) (hb : b < H)
    (P Q : ℕ → ℝ → ℝ → F)
    (hP : ∀ j ≤ m, Continuous (Function.uncurry (P j)))
    (hQ : ∀ j ≤ m, Continuous (Function.uncurry (Q j)))
    (dp : ∀ j < m, ∀ t ∈ Ioo b H, ∀ a ∈ Ioo (-R) R,
      HasDerivAt (P j t) (P (j+1) t a) a)
    (dq : ∀ j < m, ∀ t ∈ Ioo b H, ∀ a ∈ Ioo (-R) R,
      HasDerivAt (Q j t) (Q (j+1) t a) a)
    (eq : ∀ t ∈ Ioo b H, ∀ a ∈ Ioo (-R) R, P 0 t a = Q 0 t a) :
    ∀ j ≤ m, ∀ t ∈ Icc b H, ∀ a ∈ Icc (-R) R, P j t a = Q j t a := by
  have jr (j : ℕ) (hj : j ≤ m) :
      ∀ t ∈ Ioo b H, ∀ a ∈ Ioo (-R) R, P j t a = Q j t a := by
    induction j with
    | zero => exact eq
    | succ j ih =>
      intro t ht a ha
      exact (dp j hj t ht a ha).unique ((dq j hj t ht a ha).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu
        exact ih (Nat.le_of_succ_le hj) t ht u hu))
  intro j hj
  have h := eqOn_closure₂ (jr j hj) (hP j hj) (hQ j hj)
  rwa [closure_Ioo hb.ne,closure_Ioo (neg_lt_self hR).ne] at h


theorem P_eq (i j : ι) (y : Y n) (k : ℕ) (hk : k ≤ 4)
    (t : ℝ) (hi : t ∈ Icc g.b (g.H i y)) (hj : t ∈ Icc g.b (g.H j y))
    (a : ℝ) (ha : a ∈ Icc (-g.R) g.R) :
    g.P i k t y a = g.P j k t y a := by
  have c (l : ι) (r : ℕ) (hr : r ≤ 4) :
      Continuous (Function.uncurry (fun t a => g.P l r t y a)) :=
    (g.cP l r hr).comp
      (continuous_fst.prodMk ((continuous_const (y := y)).prodMk continuous_snd))
  exact jets_agree g.rad (lt_min (g.high' i y) (g.high' j y))
    (fun r s => g.P i r s y) (fun r s => g.P j r s y) (c i) (c j)
    (fun r hr s hs => g.pjet i r hr y s ⟨hs.1.le,(lt_min_iff.mp hs.2).1.le⟩)
    (fun r hr s hs => g.pjet j r hr y s ⟨hs.1.le,(lt_min_iff.mp hs.2).2.le⟩)
    (fun s hs => g.position_eq i j y s
      ⟨hs.1.le,(lt_min_iff.mp hs.2).1⟩ ⟨hs.1.le,(lt_min_iff.mp hs.2).2⟩)
    k hk t ⟨hi.1,le_min hi.2 hj.2⟩ a ha

theorem Q_eq (i j : ι) (y : Y n) (k : ℕ) (hk : k ≤ 2)
    (t : ℝ) (hi : t ∈ Icc g.b (g.H i y)) (hj : t ∈ Icc g.b (g.H j y))
    (a : ℝ) (ha : a ∈ Icc (-g.R) g.R) :
    g.Q i k t y a = g.Q j k t y a := by
  have c (l : ι) (r : ℕ) (hr : r ≤ 2) :
      Continuous (Function.uncurry (fun t a => g.Q l r t y a)) :=
    (g.cQ l r hr).comp
      (continuous_fst.prodMk ((continuous_const (y := y)).prodMk continuous_snd))
  refine jets_agree g.rad (lt_min (g.high' i y) (g.high' j y))
    (fun r s => g.Q i r s y) (fun r s => g.Q j r s y) (c i) (c j)
    (fun r hr s hs => g.qjet i r hr y s ⟨hs.1.le,(lt_min_iff.mp hs.2).1.le⟩)
    (fun r hr s hs => g.qjet j r hr y s ⟨hs.1.le,(lt_min_iff.mp hs.2).2.le⟩)
    ?_ k hk t ⟨hi.1,le_min hi.2 hj.2⟩ a ha
  intro s hs u hu
  have hsi : s ∈ Ico g.b (g.H i y) := ⟨hs.1.le,(lt_min_iff.mp hs.2).1⟩
  have hsj : s ∈ Ico g.b (g.H j y) := ⟨hs.1.le,(lt_min_iff.mp hs.2).2⟩
  change g.Q i 0 s y u = g.Q j 0 s y u
  rw [← g.actual i y s hsi u hu,← g.actual j y s hsj u hu,g.position_eq i j y s hsi hsj u hu]
  exact g.overlap i j _ (by rw [time_event]; exact g.start.le.trans hs.1.le)
    (by rw [time_event,transverse_event]; exact hsi.2)
    (by rw [time_event,transverse_event]; exact hsj.2)

/-- A zero on one top rules out a higher value of any other top there. -/
theorem dominates (i j : ι) (y : Y n) (a : ℝ) (ha : a ∈ Icc (-g.R) g.R)
    (hz : g.P i 1 (g.H i y) y a = 0) : g.H j y ≤ g.H i y := by
  by_contra! h
  have hb := (g.high' i y).le
  rw [g.P_eq i j y 1 (by decide) _ ⟨hb,le_rfl⟩ ⟨hb,h.le⟩ a ha] at hz
  exact (g.positive j y _ ⟨hb,h⟩ a ha).ne' hz

def Covered : Prop := ∀ y, ∃ i, ∃ a ∈ Ioo (-g.R) g.R, g.P i 1 (g.H i y) y a = 0

variable {g} (h : g.Covered)

def pick (y : Y n) := (h y).choose

def T (y : Y n) := g.H (pick h y) y

theorem pick_zero (y : Y n) :
    ∃ a ∈ Ioo (-g.R) g.R, g.P (pick h y) 1 (T h y) y a = 0 :=
  (h y).choose_spec

theorem le_top (i : ι) (y : Y n) : g.H i y ≤ T h y := by
  obtain ⟨a,ha,hz⟩ := pick_zero h y
  exact g.dominates (pick h y) i y a (Ioo_subset_Icc_self ha) hz

theorem continuous_top : Continuous (T h) := by
  apply continuous_of_slope (T h) g.C
  intro y z
  exact (sub_le_sub_left (le_top h (pick h y) z) _).trans (g.slope _ y z)

theorem top_high (y : Y n) : g.b ≤ T h y - g.d :=
  le_sub_iff_add_le.mpr (g.high _ y)

def field (p : Space n) : E := g.U (pick h (transverse p)) p

theorem field_eq (i : ι) (p : Space n) (ht : time n p ∈ Ico 0 (g.H i (transverse p))) :
    field h p = g.U i p :=
  g.overlap _ i p ht.1 (ht.2.trans_le (le_top h i _)) ht.2

theorem field_germ (i : ι) (p : Space n) (ht : time n p ∈ Ioo 0 (g.H i (transverse p))) :
    field h =ᶠ[𝓝 p] g.U i := by
  have htime := (time n).continuous
  have hn := isOpen_lt htime ((g.cH i).comp continuous_transverse)
  filter_upwards [htime.continuousAt.eventually (Ioi_mem_nhds ht.1),hn.mem_nhds ht.2] with x hx hy
  exact field_eq h i x ⟨hx.le,hy⟩

theorem initial {V : Space n → E}
    (base : ∀ i p, time n p = 0 → g.U i p = V p) (p : Space n) (hp : time n p = 0) :
    field h p = V p := base _ p hp

theorem solves {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
    (law : ∀ i p, time n p ∈ Ioo 0 (g.H i (transverse p)) →
      ContDiffAt ℝ 1 (g.U i) p ∧ equation A D (g.U i) p)
    (p : Space n) (ht : time n p ∈ Ioo 0 (T h (transverse p))) :
    ContDiffAt ℝ 1 (field h) p ∧ equation A D (field h) p := by
  let i := pick h (transverse p)
  have he := field_germ h i p ht
  obtain ⟨reg,sol⟩ := law i p ht
  refine ⟨reg.congr_of_eventuallyEq he,?_⟩
  unfold equation at *
  rw [he.eq_of_nhds,he.fderiv_eq (𝕜 := ℝ)]
  exact sol


section Extension
variable {F : Type}

/-- The values are frozen at the nearest point of the closed strip.
Only the extension outside the strip uses the maximum and minimum. -/
def clip (l u x : ℝ) := max l (min x u)

theorem clip_mem {l u : ℝ} (hlu : l ≤ u) (x : ℝ) : clip l u x ∈ Icc l u :=
  ⟨le_max_left _ _,max_le hlu (min_le_right _ _)⟩

theorem clip_id {l u x : ℝ} (hx : x ∈ Icc l u) : clip l u x = x := by
  rw [clip,min_eq_left hx.2,max_eq_right hx.1]

def glue (f : ι → ℝ → Y n → ℝ → F) (t : ℝ) (y : Y n) (a : ℝ) :=
  f (pick h y) (clip g.b (T h y) t) y (clip (-g.R) g.R a)

theorem glue_eq (f : ι → ℝ → Y n → ℝ → F)
    (t : ℝ) (y : Y n) (ht : t ∈ Icc g.b (T h y)) (a : ℝ) (ha : a ∈ Icc (-g.R) g.R) :
    glue h f t y a = f (pick h y) t y a := by
  rw [glue,clip_id ht,clip_id ha]

theorem glue_continuous [MetricSpace F] (f : ι → ℝ → Y n → ℝ → F)
    (cf : ∀ i, Continuous (fun z : ℝ × Y n × ℝ => f i z.1 z.2.1 z.2.2))
    (lip : ∀ i y, ∀ a ∈ Icc (-g.R) g.R, ∀ t ∈ Icc g.b (g.H i y),
      ∀ s ∈ Icc g.b (g.H i y), dist (f i t y a) (f i s y a) ≤ g.C * dist t s)
    (agree : ∀ i j y t, t ∈ Icc g.b (g.H i y) → t ∈ Icc g.b (g.H j y) →
      ∀ a ∈ Icc (-g.R) g.R, f i t y a = f j t y a) :
    Continuous (fun z : ℝ × Y n × ℝ => glue h f z.1 z.2.1 z.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := pick h z.2.1
  let v := fun w : ℝ × Y n × ℝ => clip g.b (T h w.2.1) w.1
  let s := fun w : ℝ × Y n × ℝ => min (v w) (g.H i w.2.1)
  let u := fun w : ℝ × Y n × ℝ => clip (-g.R) g.R w.2.2
  let V := fun w : ℝ × Y n × ℝ => glue h f w.1 w.2.1 w.2.2
  let W := fun w : ℝ × Y n × ℝ => f i (s w) w.2.1 (u w)
  have vm (w) : v w ∈ Icc g.b (T h w.2.1) := clip_mem (g.high' _ _).le _
  have um (w) : u w ∈ Icc (-g.R) g.R := clip_mem (neg_lt_self g.rad).le _
  have tie : s z = v z := min_eq_left (vm z).2
  have base : W z = V z := by rw [show W z = f i (s z) z.2.1 (u z) from rfl,tie]; rfl
  have cv : Continuous v :=
    continuous_const.max (continuous_fst.min ((continuous_top h).comp continuous_snd.fst))
  have cs : Continuous s := cv.min ((g.cH i).comp continuous_snd.fst)
  have cu : Continuous u := continuous_const.max (continuous_snd.snd.min continuous_const)
  have cw : Continuous W := (cf i).comp (cs.prodMk (continuous_snd.fst.prodMk cu))
  have bnd (w) : dist (V w) (W w) ≤ g.C * dist (v w) (s w) := by
    let j := pick h w.2.1
    have lo : g.b ≤ s w := le_min (vm w).1 (g.high' i w.2.1).le
    have sj : s w ∈ Icc g.b (g.H j w.2.1) :=
      ⟨lo,(min_le_left _ _).trans (vm w).2⟩
    have si : s w ∈ Icc g.b (g.H i w.2.1) := ⟨lo,min_le_right _ _⟩
    change dist (f j (v w) w.2.1 (u w)) (f i (s w) w.2.1 (u w)) ≤ _
    rw [agree i j _ _ si sj _ (um w)]
    exact lip j _ _ (um w) _ (vm w) _ sj
  have bound : Continuous (fun w => g.C * dist (v w) (s w) + dist (W w) (W z)) :=
    (continuous_const.mul (cv.dist cs)).add (cw.dist continuous_const)
  have lim : Tendsto (fun w => g.C * dist (v w) (s w) + dist (W w) (W z)) (𝓝 z) (𝓝 0) := by
    simpa only [tie,dist_self,mul_zero,add_zero] using (bound.continuousAt (x := z)).tendsto
  change Tendsto V (𝓝 z) (𝓝 (V z))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) ?_ lim
  intro w
  rw [← base]
  exact (dist_triangle _ (W w) _).trans (add_le_add_right (bnd w) _)

theorem glue_lateral (f : ι → ℝ → Y n → ℝ → F)
    (agree : ∀ i j y t, t ∈ Icc g.b (g.H i y) → t ∈ Icc g.b (g.H j y) →
      ∀ a ∈ Icc (-g.R) g.R, f i t y a = f j t y a)
    (y : Y n) (t : ℝ) (ht : t ∈ Ioo g.b (T h y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) (k : Fin n) :
    (fun v : ℝ => glue h f t (y + v • (Pi.single k 1 : Y n)) a) =ᶠ[𝓝 0]
      (fun v : ℝ => f (pick h y) t (y + v • (Pi.single k 1 : Y n)) a) := by
  let w := fun v : ℝ => y + v • (Pi.single k 1 : Y n)
  have cw : Continuous w := continuous_const.add (continuous_id.smul continuous_const)
  have hi : t < g.H (pick h y) (w 0) := by
    rw [show w 0 = y by simp [w]]
    exact ht.2
  filter_upwards [((g.cH (pick h y)).comp cw).continuousAt.eventually (Ioi_mem_nhds hi)] with v hv
  have h' : t ∈ Icc g.b (g.H (pick h y) (w v)) := ⟨ht.1.le,hv.le⟩
  have h'' : t ∈ Icc g.b (T h (w v)) := ⟨ht.1.le,h'.2.trans (le_top h _ _)⟩
  exact (glue_eq h f t (w v) h'' a (Ioo_subset_Icc_self ha)).trans
    (agree _ _ _ _ h'' h' a (Ioo_subset_Icc_self ha))

end Extension


def pos (j : ℕ) := glue h (fun i => g.P i j)
def state (j : ℕ) := glue h (fun i => g.Q i j)

theorem pos_eq (j : ℕ) (y : Y n) (t : ℝ) (ht : t ∈ Icc g.b (T h y))
    (a : ℝ) (ha : a ∈ Icc (-g.R) g.R) :
    pos h j t y a = g.P (pick h y) j t y a :=
  glue_eq h _ t y ht a ha

theorem state_eq (j : ℕ) (y : Y n) (t : ℝ) (ht : t ∈ Icc g.b (T h y))
    (a : ℝ) (ha : a ∈ Icc (-g.R) g.R) :
    state h j t y a = g.Q (pick h y) j t y a :=
  glue_eq h _ t y ht a ha

theorem pos_continuous (j : ℕ) (hj : j ≤ 4) :
    Continuous (fun z : ℝ × Y n × ℝ => pos h j z.1 z.2.1 z.2.2) :=
  glue_continuous h (fun i => g.P i j) (fun i => g.cP i j hj) (fun i => g.lipP i j hj)
    (fun i l y => g.P_eq i l y j hj)

theorem state_continuous (j : ℕ) (hj : j ≤ 2) :
    Continuous (fun z : ℝ × Y n × ℝ => state h j z.1 z.2.1 z.2.2) :=
  glue_continuous h (fun i => g.Q i j) (fun i => g.cQ i j hj) (fun i => g.lipQ i j hj)
    (fun i l y => g.Q_eq i l y j hj)

theorem early (y : Y n) (t : ℝ) (ht : t ∈ Icc (T h y-g.d) (T h y)) :
    t ∈ Icc g.b (T h y) := ⟨(top_high h y).trans ht.1,ht.2⟩

theorem late (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T h y-g.d) (T h y)) :
    t ∈ Ioo g.b (T h y) := ⟨(top_high h y).trans_lt ht.1,ht.2⟩

theorem approach (y : Y n) (ε : ℝ) (hε : 0 < ε) :
    ∃ t ∈ Ioo (T h y-g.d) (T h y), ∃ a ∈ Icc (-g.R) g.R, pos h 1 t y a < ε := by
  obtain ⟨a,ha,hz⟩ := pick_zero h y
  have c : Continuous (fun t => pos h 1 t y a) :=
    (pos_continuous h 1 (by decide)).comp (continuous_id.prodMk (continuous_const (y := (y,a))))
  have he : pos h 1 (T h y) y a < ε := by
    rw [pos_eq h 1 y (T h y) ⟨(g.high' (pick h y) y).le,le_rfl⟩ a (Ioo_subset_Icc_self ha),hz]
    exact hε
  have near : ∀ᶠ t in 𝓝[<] (T h y), t ∈ Ioo (T h y-g.d) (T h y) :=
    Ioo_mem_nhdsLT (sub_lt_self _ g.depth)
  obtain ⟨t,ht,hb⟩ := (near.and
    (c.continuousAt.continuousWithinAt.eventually (Iio_mem_nhds he))).exists
  exact ⟨t,ht,a,Ioo_subset_Icc_self ha,hb⟩

theorem axial_p (j : ℕ) (hj : j < 4) (y : Y n) (t : ℝ)
    (ht : t ∈ Icc (T h y-g.d) (T h y)) (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    HasDerivAt (pos h j t y) (pos h (j+1) t y a) a := by
  have hm := early h y t ht
  rw [pos_eq h _ _ _ hm _ (Ioo_subset_Icc_self ha)]
  apply (g.pjet _ j hj y t hm a ha).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu
  exact pos_eq h _ _ _ hm _ (Ioo_subset_Icc_self hu)

theorem axial_q (j : ℕ) (hj : j < 2) (y : Y n) (t : ℝ)
    (ht : t ∈ Icc (T h y-g.d) (T h y)) (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    HasDerivAt (state h j t y) (state h (j+1) t y a) a := by
  have hm := early h y t ht
  rw [state_eq h _ _ _ hm _ (Ioo_subset_Icc_self ha)]
  apply (g.qjet _ j hj y t hm a ha).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ha] with u hu
  exact state_eq h _ _ _ hm _ (Ioo_subset_Icc_self hu)

theorem glued_regular (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T h y-g.d) (T h y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    DifferentiableAt ℝ (field h) (event t (pos h 0 t y a) y) := by
  have hm := late h y t ht
  rw [pos_eq h _ _ _ (Ioo_subset_Icc_self hm) _ (Ioo_subset_Icc_self ha)]
  apply (g.regular _ y t hm a ha).congr_of_eventuallyEq
  apply field_germ
  rw [transverse_event,time_event]
  exact ⟨g.start.trans hm.1,hm.2⟩

theorem first_bound (y : Y n) (t : ℝ) (ht : t ∈ Ioo (T h y-g.d) (T h y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    pos h 1 t y a ≤ g.C ∧ ‖state h 1 t y a‖ ≤ g.C ∧
    ∀ k : Fin n, ∃ (K : ℝ) (W : E), |K| ≤ g.C ∧ ‖W‖ ≤ g.C ∧
      HasDerivAt (fun v : ℝ => pos h 0 t (y + v • (Pi.single k 1 : Y n)) a) K 0 ∧
      HasDerivAt (fun v : ℝ => state h 0 t (y + v • (Pi.single k 1 : Y n)) a) W 0 := by
  have hm := late h y t ht
  have ht' := Ioo_subset_Icc_self hm
  have ha' := Ioo_subset_Icc_self ha
  rw [pos_eq h _ _ _ ht' _ ha',state_eq h _ _ _ ht' _ ha']
  obtain ⟨hp,hq,hd⟩ := g.first (pick h y) y t hm a ha
  refine ⟨hp,hq,?_⟩
  intro k
  obtain ⟨K,W,hK,hW,p,q⟩ := hd k
  exact ⟨K,W,hK,hW,p.congr_of_eventuallyEq (glue_lateral h (fun i => g.P i 0)
    (fun i j z => g.P_eq i j z 0 (by decide)) y t hm a ha k),
    q.congr_of_eventuallyEq (glue_lateral h (fun i => g.Q i 0)
    (fun i j z => g.Q_eq i j z 0 (by decide)) y t hm a ha k)⟩

theorem exterior_bound (p : Space n) (ht : clock (T h) p ∈ Ioo (-g.d) 0)
    (far : ∀ a ∈ Ioo (-g.R) g.R,
      pos h 0 (time n p) (transverse p) a ≠ Cartesian.longitudinal n p) :
    spatialGradSize (field h) p ≤ g.C := by
  let i := pick h (transverse p)
  unfold clock at ht
  have hm : time n p ∈ Ioo g.b (T h (transverse p)) :=
    late h _ _ ⟨by linarith only [ht.1],sub_neg.mp ht.2⟩
  have he := field_germ h i p ⟨g.start.trans hm.1,hm.2⟩
  have hb : spatialGradSize (g.U i) p ≤ g.C := by
    apply g.exterior i p hm
    intro a ha
    have hf := far a ha
    rwa [pos_eq h _ _ _ (Ioo_subset_Icc_self hm) a (Ioo_subset_Icc_self ha)] at hf
  simp only [spatialGradSize,directional,he.fderiv_eq (𝕜 := ℝ)]
  exact hb

/-- No measurable or continuous choice of a maximizing cut enters
the regularity proof. The comparison of jets only uses overlap. -/
def chart : Chart (field h) (T h) where
  R := g.R
  d := g.d
  C := g.C
  rad := g.rad
  depth := g.depth
  bound := g.bound
  top := continuous_top h
  P := pos h
  Q := state h
  ℓ := g.ℓ
  ref := g.ref
  cP := pos_continuous h
  cQ := state_continuous h
  pjet := axial_p h
  qjet := axial_q h
  amplitude := by
    intro y t ht a ha
    have hm := early h y t ht
    rw [state_eq h _ _ _ hm a (Ioo_subset_Icc_self ha)]
    exact g.amplitude _ y t hm a ha
  positive := by
    intro y t ht a ha
    have hm : t ∈ Ico g.b (T h y) := ⟨(top_high h y).trans ht.1,ht.2⟩
    rw [pos_eq h _ _ _ (Ico_subset_Icc_self hm) a ha]
    exact g.positive _ y t hm a ha
  approach := approach h
  edges := by
    intro y
    have hm : T h y ∈ Icc g.b (T h y) := ⟨(g.high' _ _).le,le_rfl⟩
    have hr := (neg_lt_self g.rad).le
    rw [pos_eq h _ _ _ hm _ (left_mem_Icc.mpr hr),
      pos_eq h _ _ _ hm _ (right_mem_Icc.mpr hr)]
    exact g.edges _ y
  curvature := by
    intro y a ha
    have hm : T h y ∈ Icc g.b (T h y) := ⟨(g.high' _ _).le,le_rfl⟩
    rw [pos_eq h _ _ _ hm a (Ioo_subset_Icc_self ha)]
    exact g.curvature _ y a ha
  actual := by
    intro y t ht a ha
    have hm := late h y t ht
    have ht' := Ioo_subset_Icc_self hm
    have ha' := Ioo_subset_Icc_self ha
    rw [pos_eq h _ _ _ ht' _ ha',state_eq h _ _ _ ht' _ ha',field,transverse_event]
    exact g.actual _ y t (Ioo_subset_Ico_self hm) a ha
  regular := glued_regular h
  first := first_bound h
  exterior := exterior_bound h


end Cuts
end
end Cusp.FullAtlas

#print axioms Cusp.FullAtlas.Cuts.chart
#print axioms Cusp.FullAtlas.Cuts.solves

