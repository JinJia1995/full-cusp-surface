import MHDFourCusp.PlaneFlow
import MHDFourCusp.WeakEstimate

/-!
# The four physical characteristic charts and the covering of weak rays

Starting with a plane MHD solution on a subgraph, we construct all four
families on the same domain. We impose the speed gap between different states.
At a point outside the open strips each of the four rays is available.
Inside a strip the three foreign rays are available.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneRays
open Filter Set Topology MHD PlaneFlow
open scoped ContDiff
noncomputable section

abbrev Profile := PlaneEquations.Field
abbrev Track := WeakEstimate.Track

def speed (U : Profile) (i : Family) : Scalar := fun z => eigenvalue i (U z)
def X (U : Profile) (i : Family) := position (speed U i)
def α (U : Profile) (i : Family) := label (speed U i)
def Y (U : Profile) (j : Family) (p : Point) := ray (speed U j) p
def event (U : Profile) (j : Family) (p : Point) (t : ℝ) : Point := (t,Y U j p t)
def along (U : Profile) (j : Family) (p : Point) (i : Family) : ℝ → ℝ :=
  speed U i ∘ event U j p

structure Background (R : ℝ → ℝ) (U : Profile) (b : ℝ) (K : Set State) : Prop where
  slope : Slope R
  physical : ∀ p, Below R p → PlaneEquations.SolutionAt b U p
  smooth : ∀ p, Below R p → ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ U z
  states : ∀ p, Below R p → U p ∈ K
  bound : ∀ i p, Below R p → |speed U i p| < 2

def Gap (K : Set State) (δ : ℝ) :=
  ∀ i j : Family, i < j → ∀ u ∈ K, ∀ v ∈ K, δ ≤ eigenvalue j v - eigenvalue i u

structure Entrance (K : Set State) (τ A δ : ℝ) : Prop where
  gap : Gap K δ
  width : 0 < A
  pos : 0 < δ
  late : 2*A < δ*τ

structure Matches (U : Profile) (τ A δ : ℝ) (p : Point) (P : Track) : Prop where
  start : P.a = τ
  stop : P.b = p.1
  width : P.A = A
  margin : P.δ = δ
  chart : P.X = X U
  inverse : P.α = α U
  path : ∀ t, P.z t = event U P.j p t
  speeds : ∀ i t, P.speed i t = speed U i (P.z t)

def tracks (U : Profile) (τ A δ : ℝ) (p : Point) : Set Track :=
  {P | Matches U τ A δ p P}

variable {R : ℝ → ℝ} {U : Profile} {b A τ δ : ℝ} {K : Set State} {p : Point}
  {i j : Family} {t : ℝ} {P : Track}

theorem Background.velocity (h : Background R U b K) (i : Family) :
    Velocity R (speed U i) := by
  refine ⟨h.slope,fun z hz => mem_safe ?_ (h.bound i z hz)⟩
  filter_upwards [h.smooth z hz,(h.physical z hz).near] with w hw hp
  exact (eigenvalue_smooth i hp.admissible).comp w hw

theorem Background.characteristic (h : Background R U b K) (i : Family) (hp : Below R p) :
    PlaneEquations.CharacteristicAt i U (X U i) (p.1,α U i p) := by
  have ht := (h.velocity i).travel hp
  exact ⟨ht.smooth.of_le (by decide),ht.near.mono fun _ he => he.speed⟩

theorem Background.jacobian (h : Background R U b K) (i : Family) (hp : Below R p) :
    Interaction.spacing (X U i) (p.1,α U i p) =
      Real.exp (∫ s in (0:ℝ)..p.1, dx (speed U i) (s,Y U i p s)) :=
  ((h.velocity i).travel hp).spacing

theorem Background.inverse (h : Background R U b K) (i : Family) (hp : Below R p) :
    ContDiffAt ℝ ∞ (α U i) p ∧
    Crossing.ChartAt (X U i) (α U i) p (eigenvalue i (U p)) :=
  ⟨((h.velocity i).travel hp).inverse_smooth,(h.velocity i).chart hp⟩

theorem Background.event_end (h : Background R U b K) (j : Family) (hp : Below R p) :
    event U j p p.1 = p := Prod.ext rfl ((h.velocity j).at_end hp)

theorem Background.event_below (h : Background R U b K) (j : Family) (hp : Below R p)
    (ht : t ∈ Icc 0 p.1) : Below R (event U j p t) :=
  (h.velocity j).below hp ht

theorem Background.ray_ode (h : Background R U b K) (j : Family) (hp : Below R p)
    (ht : t ∈ Icc 0 p.1) : HasDerivAt (Y U j p) (along U j p j t) t :=
  (h.velocity j).ode hp ht

theorem Background.strip_order (h : Background R U b K) (hg : Gap K δ)
    (hij : i < j) (hp : Below R p)
    (hi : |α U i p| ≤ A) (hj : |α U j p| ≤ A) :
    -2 * A + δ * p.1 ≤ 0 := by
  have hi' : |Y U i p 0| ≤ A := by rw [Y,(h.velocity i).initial hp]; exact hi
  have hj' : |Y U j p 0| ≤ A := by rw [Y,(h.velocity j).initial hp]; exact hj
  have d (k : Family) (s : ℝ) (hs : s ∈ Icc 0 p.1) := h.ray_ode k hp hs
  have gap : ∀ s ∈ Ioo 0 p.1, δ ≤ along U j p j s - along U i p i s :=
    fun _ hs => hg i j hij _ (h.states _ (h.event_below i hp (Ioo_subset_Icc_self hs)))
      _ (h.states _ (h.event_below j hp (Ioo_subset_Icc_self hs)))
  have e := Crossing.strip_separation hp.1 hi' hj'
    (fun s hs => (d i s hs).continuousAt.continuousWithinAt)
    (fun s hs => (d j s hs).continuousAt.continuousWithinAt)
    (fun s hs => d i s (Ioo_subset_Icc_self hs)) (fun s hs => d j s (Ioo_subset_Icc_self hs)) gap
  rwa [Y,Y,(h.velocity j).at_end hp,(h.velocity i).at_end hp,sub_self] at e

theorem Entrance.time_pos (e : Entrance K τ A δ) : 0 < τ := by
  by_contra! hn
  have h := mul_nonpos_of_nonneg_of_nonpos e.pos.le hn
  linarith [e.late,e.width]

theorem Background.separated (h : Background R U b K) (e : Entrance K τ A δ)
    (hp : Below R p) (ht : τ ≤ p.1) (hi : |α U i p| ≤ A) (hj : |α U j p| ≤ A) : i = j := by
  have hlate := e.late.trans_le (mul_le_mul_of_nonneg_left ht e.pos.le)
  rcases lt_trichotomy i j with lt|eq|lt
  · linarith [h.strip_order e.gap lt hp hi hj]
  · exact eq
  · linarith [h.strip_order e.gap lt hp hj hi]

def orient (j i : Family) : ℝ := if i < j then 1 else -1

theorem Background.segment (h : Background R U b K) (e : Entrance K τ A δ)
    (hp : Below R p) (hne : i ≠ j) :
    Crossing.Segment (X U i) (α U i) (Y U j p) (along U j p i) (along U j p j)
      (Icc τ p.1) (orient j i) δ := by
  have sub : Icc τ p.1 ⊆ Icc 0 p.1 := Icc_subset_Icc_left e.time_pos.le
  refine ⟨fun t ht => (h.inverse i (h.event_below j hp (sub ht))).2,
    fun t ht => h.ray_ode j hp (sub ht),?_,e.pos,?_⟩
  · unfold orient; split <;> simp
  · intro t ht
    have hu := h.states _ (h.event_below j hp (sub ht))
    rcases lt_or_gt_of_ne hne with l|l
    · rw [orient,if_pos l,one_mul]
      exact e.gap i j l _ hu _ hu
    · rw [orient,if_neg (not_lt.mpr l.le),neg_one_mul,neg_sub]
      exact e.gap j i l _ hu _ hu

theorem Background.track (h : Background R U b K) (e : Entrance K τ A δ)
    (hp : Below R p) (ht : τ ≤ p.1) (hj : A ≤ |α U j p|) :
    ∃ P ∈ tracks U τ A δ p, P.j = j := by
  have sub : Icc τ p.1 ⊆ Icc 0 p.1 := Icc_subset_Icc_left e.time_pos.le
  let P : Track := {
    j := j
    a := τ
    b := p.1
    A := A
    δ := δ
    order := ht
    width := e.width
    gap_pos := e.pos
    X := X U
    α := α U
    Y := Y U j p
    speed := along U j p
    sign := orient j
    segment := fun i hi => h.segment e hp hi
    own := fun t hs => by
      change A ≤ |label (speed U j) (t,ray (speed U j) p t)|
      rw [(h.velocity j).constant_label hp (sub hs)]
      exact hj
    separated := fun t hs _ _ => h.separated e (h.event_below j hp (sub hs)) hs.1 }
  exact ⟨P,⟨rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl⟩,rfl⟩

theorem Matches.time (m : Matches U τ A δ p P) (e : Entrance K τ A δ)
    (ht : t ∈ Icc P.a P.b) : t ∈ Icc 0 p.1 := by
  rw [m.start,m.stop] at ht
  exact ⟨e.time_pos.le.trans ht.1,ht.2⟩

theorem Matches.below (m : Matches U τ A δ p P) (h : Background R U b K)
    (e : Entrance K τ A δ) (hp : Below R p) (ht : t ∈ Icc P.a P.b) :
    Below R (P.z t) := by
  rw [m.path]
  exact h.event_below P.j hp (m.time e ht)

theorem Matches.endpoint (m : Matches U τ A δ p P) (h : Background R U b K)
    (hp : Below R p) : P.z P.b = p := by
  rw [m.path,m.stop,h.event_end _ hp]

theorem Matches.label (m : Matches U τ A δ p P) (i : Family) (t : ℝ) :
    P.lab i t = α U i (P.z t) := by
  unfold Wall.Ray.lab Crossing.label
  rw [m.inverse]
  rfl

theorem Matches.flow (m : Matches U τ A δ p P) (h : Background R U b K)
    (e : Entrance K τ A δ) (hp : Below R p) : WeakEstimate.Flow P U b K := by
  have inside (t : ℝ) (ht : t ∈ Icc P.a P.b) := m.below h e hp ht
  refine ⟨fun t ht => h.physical _ (inside t ht),fun t ht => h.smooth _ (inside t ht),
    fun t ht => h.states _ (inside t ht),fun i t _ => m.speeds i t,?_,?_,?_⟩
  · intro t ht
    have y : P.Y = Y U P.j p := funext fun u => congrArg Prod.snd (m.path u)
    rw [m.speeds,m.path,y]
    exact h.ray_ode P.j hp (m.time e ht)
  · intro i t ht
    rw [Wall.Ray.q,m.label,m.chart]
    exact h.characteristic i (inside t ht.1)
  · intro i t ht
    rw [Wall.Ray.q,m.label,m.chart]
    exact ((h.velocity i).travel (inside t ht.1)).smooth

theorem Matches.exterior (m : Matches U τ A δ p P) (h : Background R U b K)
    (hp : Below R p) : P.b ∈ P.region none ↔ ∀ i, A ≤ |α U i p| := by
  constructor
  · intro hb i
    have h' := P.exterior_all hb i
    rwa [m.width,m.label,m.endpoint h hp] at h'
  · intro outside
    refine ⟨⟨P.order,le_rfl⟩,fun i _ => ?_⟩
    rw [m.width,m.label,m.endpoint h hp]
    exact outside i

theorem Background.covered (h : Background R U b K) (e : Entrance K τ A δ)
    (hp : Below R p) (ht : τ ≤ p.1) : WeakEstimate.Covered (tracks U τ A δ p) := by
  intro P m out i
  change Matches U τ A δ p P at m
  have ext := (m.exterior h hp).mp out
  obtain ⟨Q,n,hj⟩ := h.track e hp ht (ext i)
  change Matches U τ A δ p Q at n
  exact ⟨Q,n,hj,(n.endpoint h hp).trans (m.endpoint h hp).symm,(n.exterior h hp).mpr ext⟩

theorem Background.event_cone (h : Background R U b K) (j : Family) (hp : Below R p)
    (ht : t ∈ Icc 0 p.1) : event U j p t ∈ cone p := (h.velocity j).cone hp ht

theorem Background.own_label (h : Background R U b K) (j : Family) (hp : Below R p)
    (ht : t ∈ Icc 0 p.1) : α U j (event U j p t) = α U j p :=
  (h.velocity j).constant_label hp ht

theorem Background.initial (h : Background R U b K) (j : Family) {a : ℝ} (ha : 0 < R a) :
    X U j (0,a) = a ∧ α U j (0,a) = a ∧ Interaction.spacing (X U j) (0,a) = 1 := by
  have e := (h.velocity j).initial_slice ha
  exact ⟨e.position_eq,e.label_eq,(h.velocity j).initial_spacing ha⟩

theorem Background.foreign (h : Background R U b K) (e : Entrance K τ A δ)
    (hp : Below R p) (ht : τ ≤ p.1) (hi : |α U i p| ≤ A) (hne : j ≠ i) :
    ∃ P ∈ tracks U τ A δ p, P.j = j ∧ P.b ∈ P.region (some i) := by
  have hj : A ≤ |α U j p| := le_of_not_ge
    (fun h' => hne (h.separated e hp ht h' hi))
  obtain ⟨P,m,hj'⟩ := h.track e hp ht hj
  change Matches U τ A δ p P at m
  refine ⟨P,m,hj',⟨P.order,le_rfl⟩,?_,?_⟩
  · rw [hj']; exact hne.symm
  · rw [m.label,m.endpoint h hp,m.width]
    exact hi

/-- The gap and strict speed hypotheses are simultaneous on one neighborhood
of the oblique rest state. -/
theorem rest_neighborhood :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
      (∀ i, ∀ u ∈ Metric.closedBall rest r, |eigenvalue i u| < 2) ∧
      Gap (Metric.closedBall rest r) (1/2) := by
  obtain ⟨d,hd,hsub,_,gap⟩ := Wall.mhd_gap_ball
  have h : ∀ᶠ u in 𝓝 rest, ∀ i, |eigenvalue i u| < 2 := by
    apply eventually_all.mpr
    intro i
    exact (eigenvalue_smooth i rest_oblique).continuousAt.abs.eventually
      (gt_mem_nhds (show |eigenvalue i rest| < 2 by
        simpa using (show |i.c| < 2 by linarith [Wall.rest_bound i])))
  obtain ⟨c,hc,hc'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  have sub := Metric.closedBall_subset_closedBall (x := rest) (min_le_left d c)
  exact ⟨min d c,lt_min hd hc,sub.trans hsub,fun i u hu =>
    hc' (Metric.closedBall_subset_closedBall (min_le_right d c) hu) i,
    fun i j hij u hu v hv => gap _ _ (Family.lt_iff.mp hij) _ (sub hu) _ (sub hv)⟩

end
end MHDFourCusp.PlaneRays

