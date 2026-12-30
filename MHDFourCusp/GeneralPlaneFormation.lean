import MHDFourCusp.GeneralPlaneDomain
import MHDFourCusp.GeneralSpacelike

/-!
# General initial test, plane case

The constants and amplitude threshold precede the profile. The
actual plane time, longitude and terminating label are chosen before
the ambient open state neighborhood. The greatest development has
the exact first slice, including ties. All four physical residues
are measured in that development.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 12400
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology
open FullAtlas (event)
open FullCover (Angles)
open PlaneRays (Profile)
open scoped ContDiff

structure PlaneBounds where
  D : ℝ
  A : ℝ
  s : ℝ
  W : ℝ
  L : ℝ
  E : ℝ
  r : ℝ
  C : ℝ
  K : Set State
  positive : 0 < A ∧ 0 < s ∧ 0 < W ∧ 0 < L ∧ 0 < E ∧ 0 < r ∧ 0 < C
  scales : 0 ≤ D ∧ D*17 < A ∧ 4*A < s
  compact : IsCompact K
  zone : K ⊆ General.zone

def PlaneExpansion (d : Family → Localization.Profile) (ε C : ℝ) (t a x : Family → ℝ) : Prop :=
  ∀ i, |t i-((d i).τ/ε+(d i).σ)| ≤ C*ε ∧
    |x i-((d i).c*t i+(d i).ξ)| ≤ 2*C*ε ∧
    |a i-((d i).a₀+ε*(d i).β)| ≤ C*ε^2

structure PlaneResult (b : ℝ) (φ : ℝ → State) (ε ρ : ℝ) (c : PlaneBounds)
    (d : Family → Localization.Profile) (t a x : Family → ℝ) (l : ℝ)
    (R G : ℝ → ℝ) (U : Profile) : Prop where
  actual : FourPlane b φ d c.A c.s c.W c.L c.E 1 c.r c.C ε c.K R U t a x
  support : ∀ y, c.D < |y| → φ y = 0
  prior : TimeBelow b φ ε c.A c.W c.L t x
  reach : ReachBelow b φ ε c.W c.L t x
  expansion : PlaneExpansion d ε c.C t a x
  gap : Gap c.W t x
  envelope : Envelope t x l c.W (c.L/ε) G
  neighborhood : Cauchy.Neighborhood (Metric.ball (background b) ρ)
  spacelike : Spacelike (Metric.ball (background b) ρ)
  realize : ∀ V : Set State, IsOpen V → V ⊆ Ω → Metric.ball (background b) ρ ⊆ V →
    ∃ v : Development (Cauchy.problem V (cauchyDatum b φ ε 0)),
      PlaneLifted v R U ∧ (∀ y z, v.sol (event 0 y z) = background b + ε • φ y) ∧
      PlaneDomain v G t x l ∧ ∀ i, PlaneColumn v i U (t i) (a i) (x i)

theorem FourPlane.expansion {b ε A s W L E δ r C : ℝ} {φ : ℝ → State} {K : Set State}
    {R : ℝ → ℝ} {U : Profile} {t a x : Family → ℝ} {d : Family → Localization.Profile}
    (h : FourPlane b φ d A s W L E δ r C ε K R U t a x) (hv : ∀ i, |(d i).c| ≤ 2) :
    PlaneExpansion d ε C t a x := by
  intro i
  have cost := (h.face i).location
  have u := abs_nonneg (a i-(d i).a₀)
  have v := abs_nonneg (x i-(d i).position ε)
  refine ⟨(show |t i-(d i).time ε| ≤ C*ε by linarith only [u,v,cost]),?_,(h.face i).shift⟩
  have mul := mul_le_mul_of_nonneg_right (hv i) (abs_nonneg (t i-(d i).time ε))
  rw [← abs_mul] at mul
  rw [show x i-((d i).c*t i+(d i).ξ) =
    (x i-(d i).position ε)-(d i).c*(t i-(d i).time ε) by
      unfold Localization.Profile.position; ring]
  exact (abs_sub _ _).trans (by linarith only [cost,mul,u,v])

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D : ℝ}

theorem plane_family (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hs : ∀ p x, D < |x| → φ p x = 0) :
    ∃ c : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ ε₀ > (0:ℝ),
    ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ p, ∃ t y x l R G U,
      PlaneResult (b p) (φ p) ε ρ c (timingData (hb p) (hm p)) t y x l R G U := by
  let D' := max D 0
  have hd : 0 ≤ D' := le_max_right _ _
  have support (p x) (hx : D' < |x|) := hs p x ((le_max_left _ _).trans_lt hx)
  let A := D'*17+1
  let s := 4*A+1
  have ha : D'*17 < A := lt_add_one _
  have ht : 4*A < s := lt_add_one _
  have a₀ : 0 < A := by unfold A; positivity
  have s₀ : 0 < s := by unfold s; positivity
  obtain ⟨L,hL,K,hK,hz,E,hE,W,hW,all⟩ := reach_with_time hb hc hm hf hd support ha ht
  obtain ⟨r,hr,C,hC,get⟩ := all 1 zero_lt_one
  let c₀ : PlaneBounds := ⟨D',A,s,W,L,E,r,C,K,⟨a₀,s₀,hW,hL,hE,hr,hC⟩,⟨hd,ha,ht⟩,hK,hz⟩
  obtain ⟨ρ₀,hρ₀,safe⟩ := spacelike_radius
  refine ⟨c₀,ρ₀,hρ₀,?_⟩
  intro ρ hρ
  obtain ⟨ball,space⟩ := safe ρ hρ
  have costs := small_until hb hc (fun p => (hm p).profile) hf hd support ha ht
    (L := L+1) (by positivity) hρ.1
  obtain ⟨ε₀,hε₀,choose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((get r hr le_rfl).and (end_gap hb hc hm hf hs W C)).and costs)
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he p
  obtain ⟨⟨all,price⟩,small⟩ := choose he
  obtain ⟨R,U,t,y,x,plane,prior,reach⟩ := all p
  let d := timingData (hb p) (hm p)
  have gap : Gap W t x := by
    apply price p
    intro i
    have fee := (plane.face i).location
    have pos := abs_nonneg (y i-(d i).a₀)
    have u := abs_nonneg (t i-(d i).time ε)
    have v := abs_nonneg (x i-(d i).position ε)
    change |t i-(d i).time ε| ≤ C*ε ∧ |x i-(d i).position ε| ≤ C*ε
    constructor <;> linarith only [fee,pos,u,v]
  obtain ⟨l,G,env⟩ := plane.envelope s₀.le hW gap
  have speeds (i) : |(d i).c| ≤ 2 := (abs_c i (hb p)).le.trans (by norm_num)
  obtain ⟨hood,space'⟩ := space _ (hb p)
  refine ⟨t,y,x,l,R,G,U,plane,support p,prior,reach,plane.expansion speeds,gap,env,hood,space',?_⟩
  intro V op press sub
  obtain ⟨v,lifted,hits⟩ := plane.lift s₀.le (hm p).profile (hb p) ball he.1 (small p)
    op press sub
  refine ⟨v,lifted,?_,domain_of_envelope env hW.le reach (hb p) ball sub he.1
    (small p) lifted.1 hits,hits⟩
  intro y z
  rw [v.trace _ (FullAtlas.time_event _ _ _),Cauchy.initial_value,cauchyDatum,CartesianEnergy.asDatum,datum,
    Cartesian.joinSpace_zero,Pi.zero_apply,add_zero]
  rfl

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.FourPlane.expansion
#print axioms MHDFourCusp.MHD.General.plane_family
