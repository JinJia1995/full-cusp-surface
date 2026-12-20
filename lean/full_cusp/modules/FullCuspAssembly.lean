import FullCuspStrip
import FullCuspOverlap
import FullCuspBoundary

/-!
# The incoming solution from independent clock cuts

The input consists of separate physical fields with the same initial
datum, the estimates on each cut, and the clock family. Neither agreement
on overlaps nor the existence of a contact on every transverse line is an
input. The comparison speed can be chosen before the clocks by
'Overlap.comparison'. The additional conditions used to identify the
boundary of a greatest development are isolated at the end.
-/
namespace Cusp.FullAtlas

open Set Filter Asymptotics Cartesian Chain TerminalUpgrade FullBoundary
open scoped Topology
noncomputable section

namespace Separate
variable {ι : Type} {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (g : Separate ι n E)

theorem begin_time (i : ι) (y : Y n) : g.b ∈ Ico g.b (g.H i y) :=
  ⟨le_refl _,(lt_add_of_pos_right _ g.depth).trans_le (g.high i y)⟩

theorem entrance_continuous (i : ι) (y : Y n) : Continuous (g.P i 0 g.b y) :=
  (g.cP i 0 (by decide)).comp ((continuous_const (y := g.b)).prodMk
    ((continuous_const (y := y)).prodMk continuous_id))

theorem increasing (i : ι) (y : Y n) :
    StrictMonoOn (g.P i 0 g.b y) (Icc (-g.R) g.R) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (g.entrance_continuous i y).continuousOn
  intro a ha
  rw [interior_Icc] at ha
  have ht := g.begin_time i y
  rw [(g.pjet i 0 (by decide) y g.b (Ico_subset_Icc_self ht) a ha).deriv]
  exact g.positive i y g.b ht a (Ioo_subset_Icc_self ha)

/-- The central position is between the two endpoints of any other
entrance interval. Small errors about one increasing plane chart
suffice for this strict inequality. -/
def Cross : Prop :=
  ∀ i j y, g.P j 0 g.b y (-g.R) < g.P i 0 g.b y 0 ∧
    g.P i 0 g.b y 0 < g.P j 0 g.b y g.R

theorem cross_from_margin {f : ℝ → ℝ} {δ : ℝ}
    (low : f (-g.R) + 2*δ < f 0) (high : f 0 + 2*δ < f g.R)
    (near : ∀ i y, ∀ a ∈ Icc (-g.R) g.R, |g.P i 0 g.b y a - f a| ≤ δ) :
    g.Cross := by
  intro i j y
  have h := (neg_lt_self g.rad).le
  have mid := abs_le.mp (near i y 0 ⟨neg_nonpos.mpr g.rad.le,g.rad.le⟩)
  have left := abs_le.mp (near j y _ (left_mem_Icc.mpr h))
  have right := abs_le.mp (near j y _ (right_mem_Icc.mpr h))
  exact ⟨by linarith only [left.2,mid.1,low],by linarith only [right.1,mid.2,high]⟩

theorem common_entrance (cross : g.Cross) (i j : ι) (y : Y n)
    (same : ∀ x, g.U i (event g.b x y) = g.U j (event g.b x y))
    (a : ℝ) (ha : a ∈ Ioo (-g.R) g.R) :
    g.P i 0 g.b y a = g.P j 0 g.b y a := by
  let f := g.P i 0 g.b y
  let k := g.P j 0 g.b y
  let B := {z : ℝ | k (-g.R) < f z ∧ f z < k g.R}
  let D := {z : ℝ | f z ≠ k z}
  have cf : Continuous f := g.entrance_continuous i y
  have ck : Continuous k := g.entrance_continuous j y
  have hb : IsOpen B := (isOpen_lt continuous_const cf).inter (isOpen_lt cf continuous_const)
  have hd : IsOpen D := isOpen_ne_fun cf ck
  have lr := (neg_lt_self g.rad).le
  have mon : StrictMonoOn k (Icc (-g.R) g.R) := g.increasing j y
  have sub : Ioo (-g.R) g.R ⊆ B ∪ D := by
    intro z hz
    by_cases he : f z = k z
    · exact Or.inl ⟨(mon (left_mem_Icc.mpr lr) (Ioo_subset_Icc_self hz) hz.1).trans_eq
        he.symm,he.trans_lt (mon (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr lr) hz.2)⟩
    · exact Or.inr he
  by_contra ne
  obtain ⟨z,hz,⟨hl,hr⟩,neq⟩ := isPreconnected_Ioo B D hb hd sub
    ⟨0,⟨neg_lt_zero.mpr g.rad,g.rad⟩,cross i j y⟩ ⟨a,ha,ne⟩
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc lr ck.continuousOn
    (show f z ∈ Icc (k (-g.R)) (k g.R) from ⟨hl.le,hr.le⟩)
  have hu' : u ∈ Ioo (-g.R) g.R := by
    exact ⟨hu.1.lt_of_ne fun h => hl.ne (h.symm ▸ eq),
      hu.2.lt_of_ne fun h => hr.ne' (h ▸ eq)⟩
  have hq : g.Q i 0 g.b y z = g.Q j 0 g.b y u := by
    rw [← g.actual i y _ (g.begin_time i y) z hz,← g.actual j y _ (g.begin_time j y) u hu']
    change g.U i (event g.b (f z) y) = g.U j (event g.b (k u) y)
    rw [eq,same]
  have hℓ := g.amplitude i y _ (Ico_subset_Icc_self (g.begin_time i y)) z hz
  rw [hq,g.amplitude j y _ (Ico_subset_Icc_self (g.begin_time j y)) u hu'] at hℓ
  exact neq (eq.symm.trans (congrArg k hℓ))

end Separate

namespace Assembly

variable {ι : Type} {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set E} {ν L : ℝ} {P : Problem n E} {g : Separate ι n E}

/-- Uniform estimates in physical coordinates on individual cuts.
The constant L only controls the time slopes, not the size of the
derivatives of the physical field. -/
structure OnCuts (P : Problem n E) (K : Set E) (L : ℝ) (g : Separate ι n E) : Prop where
  law : ∀ i, Overlap.Classical P.A P.D K (g.H i) (g.U i)
  base : ∀ i p, time n p = 0 → g.U i p = P.g p
  nonneg : 0 ≤ L
  slope : ∀ i y z, g.H i y - g.H i z ≤ L * dist y z
  crossing : g.Cross

variable (compare : Overlap.Compares P.A P.D K ν) (small : L*ν < 1)
  (data : OnCuts P K L g)

include compare small data in
theorem common (i j : ι) :
    EqOn (g.U i) (g.U j) (Overlap.domain (g.H i) ∩ Overlap.domain (g.H j)) :=
  compare L data.nonneg small _ _ (data.slope i) (data.slope j)
    _ _ (data.law i) (data.law j) (fun p hp => (data.base i p hp).trans (data.base j p hp).symm)

def synchronize : Cuts ι n E where
  toSeparate := g
  overlap := fun i j _ ht hi hj => common compare small data i j ⟨⟨ht,hi⟩,ht,hj⟩
  entrance := by
    intro i j y a ha
    apply g.common_entrance data.crossing i j y _ a ha
    intro x
    exact common compare small data i j (by
      simp only [Overlap.domain,mem_inter_iff,mem_setOf_eq,time_event,transverse_event]
      exact ⟨⟨g.start.le,(g.begin_time _ _).2⟩,g.start.le,(g.begin_time _ _).2⟩)



section Incoming
open Cuts

variable {k : Cuts ι n E} (h : k.Covered) (hdata : OnCuts P K L k.toSeparate)

theorem positive (y : Y n) : 0 < T h y := k.start.trans (k.high' (pick h y) y)

include hdata in
theorem slope (y z : Y n) : T h y - T h z ≤ L * dist y z :=
  (sub_le_sub_left (le_top h (pick h y) z) _).trans (hdata.slope _ y z)

include hdata in
theorem lifted_slope (p q : Space n) : T h (transverse p) - T h (transverse q) ≤ L * dist p q := by
  refine (slope h hdata _ _).trans (mul_le_mul_of_nonneg_left ?_ hdata.nonneg)
  exact (dist_pi_le_iff dist_nonneg).mpr fun j =>
    (dist_pi_le_iff dist_nonneg).mp (le_refl (dist p q)) (some j.succ)

include hdata in
theorem smooth (p : Space n) (hp : p ∈ below (T h)) :
    ContDiffWithinAt ℝ 1 (field h) (world n) p := by
  let i := pick h (transverse p)
  have point : p ∈ Overlap.domain (k.H i) := hp
  have neigh : Overlap.domain (k.H i) ∈ 𝓝[world n] p :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (time n).continuous ((k.cH i).comp continuous_transverse)).mem_nhds point.2))
  have reg := ((hdata.law i).smooth p point).mono_of_mem_nhdsWithin neigh
  exact reg.congr_of_eventuallyEq
    (mem_of_superset neigh (fun z hz => field_eq h i z hz)) (field_eq h i p point)

include hdata in
theorem classical : Overlap.Classical P.A P.D K (T h) (field h) := by
  refine ⟨continuous_top h,fun p hp => (hdata.law (pick h (transverse p))).safe hp,
    fun p hp => (smooth h hdata p hp).mono (fun _ ht => ht.1),?_⟩
  intro p hp pt
  refine (solves h (A := P.A) (D := P.D) ?_ p ⟨pt,hp.2⟩).2
  intro i p ht
  exact ⟨(hdata.law i).smooth.contDiffAt
    (Overlap.domain_nhds (k.cH i) (Ioo_subset_Ico_self ht) ht.1),
    (hdata.law i).pde p (Ioo_subset_Ico_self ht) ht.1⟩

structure Periodic (P : Problem n E) (k : Separate ι n E) : Prop where
  height : ∀ i (j : Fin n) (p : Space n),
    k.H i (transverse (p + P.period j • e (some j.succ))) = k.H i (transverse p)
  state : ∀ i (j : Fin n), Function.Periodic (k.U i) (P.period j • e (some j.succ))

variable (per : Periodic P k.toSeparate)

include per in
theorem periodic_top (j : Fin n) (p : Space n) :
    T h (transverse (p + P.period j • e (some j.succ))) = T h (transverse p) := by
  let q := p + P.period j • e (some j.succ)
  exact le_antisymm (((per.height (pick h (transverse q)) j p).le).trans (le_top h _ _))
    (((per.height (pick h (transverse p)) j p).ge).trans (le_top h _ _))

theorem shift_time (j : Fin n) (p : Space n) (l : ℝ) :
    time n (p + l • e (some j.succ)) = time n p := by simp [time,e]

def incoming (ν : ℝ) (hv : 0 < ν) (above : L*ν < 1) :
    Development (fixedCone P K ν) where
  dom := below (T h)
  sol := field h
  nonneg := fun _ hp => hp.1
  relative := by
    have eq : downstairs (below (T h)) = {p | time n p < T h (transverse p)} := by
      ext p
      constructor
      · rintro (hp|hp)
        · exact hp.trans (positive h _)
        · exact hp.2
      · intro hp
        rcases lt_or_ge (time n p) 0 with h'|h'
        · exact Or.inl h'
        · exact Or.inr ⟨h',hp⟩
    rw [eq]
    exact isOpen_lt (time n).continuous ((continuous_top h).comp continuous_transverse)
  initial := by
    intro p hp
    exact ⟨hp.ge,hp.trans_lt (positive h _)⟩
  segment := by
    intro p hp t ht
    simp only [below,mem_setOf_eq,vertical,time_event,transverse_event]
    exact ⟨ht.1,ht.2.trans_lt hp.2⟩
  periodic := by
    intro j p
    change (0 ≤ time n (p + P.period j • e (some j.succ)) ∧
      time n (p + P.period j • e (some j.succ)) < T h (transverse (p + P.period j • e (some j.succ)))) ↔ _
    rw [shift_time,periodic_top h per]
    rfl
  shift := by
    intro j p hp
    let i := pick h (transverse p)
    change field h (p + P.period j • e (some j.succ)) = k.U i p
    rw [field_eq h i,per.state i j p]
    rw [shift_time,per.height i j]
    exact hp
  safe := (classical h hdata).safe
  trace := initial h hdata.base
  smooth := smooth h hdata
  solves := (classical h hdata).pde
  complete := complete_incoming hv hdata.nonneg above (lifted_slope h hdata)
    (fun _ _ _ hw => hw)

end Incoming


section Whole
variable {X : Separate ι 2 E} {Q : Problem 2 E}
    (agree : Overlap.Compares Q.A Q.D K ν) (hv : 1 ≤ ν) (hs : L*ν < 1)
    (fields : OnCuts Q K L X) (periods : Periodic Q X)
    (G : (synchronize agree hs fields).Geometry)
    (clocks : Cuts.ClockData G)

include agree hv hs fields periods G clocks in
/-- The physical equation, the incoming development and every singular
fiber are produced from the family of individual first-contact problems.
Only the statement about a greatest development requires extensions at
regular boundary points. -/
theorem whole_cusp_from_cuts :
    ∃ (d : Development (fixedCone Q K ν)) (T : Y 2 → ℝ) (g : Chart d.sol T),
      d.dom = below T ∧ Continuous T ∧ (∀ y, 0 < T y) ∧
      (∀ p q, T (transverse p)-T (transverse q) ≤ L*dist p q) ∧
      (∀ p ∈ d.dom, ∀ i, time 2 p < X.H i (transverse p) → d.sol p = X.U i p) ∧
      (∀ y, IsGreatest (range (fun i => X.H i y)) (T y)) ∧
      Topology.IsEmbedding g.contact ∧
      (∀ p, PhysicalGradientSingular (clock T) (spatialGradSize d.sol) 0 p ↔
        p ∈ range g.contact) ∧
      ∀ y, (∀ x, PhysicalGradientSingular (clock T) (spatialGradSize d.sol) 0
          (event (T y) x y) ↔ x = g.location y) ∧
        g.center y ∈ Ioo (-g.R) g.R ∧
        (∀ a ∈ Icc (-g.R) g.R, g.P 1 (T y) y a = 0 ↔ a = g.center y) ∧
        g.P 2 (T y) y (g.center y) = 0 ∧ 0 < g.P 3 (T y) y (g.center y) ∧
        g.Q 1 (T y) y (g.center y) ≠ 0 ∧
        Tendsto (g.path y) (𝓝[<] (T y)) (𝓝 (g.contact y)) ∧
        Tendsto (fun t => ‖directional e (some 0) d.sol (g.path y t)‖) (𝓝[<] (T y)) atTop ∧
        ∃ H : ℝ → E,
          (∀ᶠ z in 𝓝 (0:ℝ),
            Tendsto (fun t => d.sol (event t (g.location y+z) y)) (𝓝[<] (T y)) (𝓝 (H z))) ∧
          (fun z => H z - g.Q 0 (T y) y (g.center y) -
            signedCbrt z • (signedCbrt (6 / g.P 3 (T y) y (g.center y)) •
              g.Q 1 (T y) y (g.center y))) =O[𝓝 0] (fun z => |z| ^ (2/3 : ℝ)) := by
  let h := (synchronize agree hs fields).cover_contacts G clocks
  exact ⟨incoming h fields periods ν (zero_lt_one.trans_le hv) hs,Cuts.T h,Cuts.chart h,rfl,
    Cuts.continuous_top h,positive h,lifted_slope h fields,
    fun p hp i hi => Cuts.field_eq h i p ⟨hp.1,hi⟩,fun y =>
      ⟨⟨Cuts.pick h y,rfl⟩,by rintro _ ⟨i,rfl⟩; exact Cuts.le_top h i y⟩,
    (Cuts.chart h).full_cusp_atlas⟩

end Whole
end Assembly
end
end Cusp.FullAtlas

#print axioms Cusp.FullAtlas.Assembly.synchronize
#print axioms Cusp.FullAtlas.Assembly.incoming
#print axioms Cusp.FullAtlas.Assembly.whole_cusp_from_cuts
