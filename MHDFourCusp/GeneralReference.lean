import MHDFourCusp.GeneralReferenceFields

/-!
# General plane reference all the way to the four entrance graphs

The horizontal integral of the first derivative envelope costs only
a power after exponentiation. The closed buffer is on one smooth
solution, selected independently of any perturbation.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 11000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology MeasureTheory
open PlaneRays (Profile)
open PlaneFlow (Below Point)
open RegularCost (majorant)
open scoped ContDiff

structure Reference (N n : ℕ) (b : ℝ) (φ : ℝ → State) (ε M H : ℝ) (c : PlaneBounds)
    (t : Family → ℝ) (G T : ℝ → ℝ) (V : Profile) : Prop where
  amplitude : ε ∈ Ioo (0:ℝ) 1
  times : ∀ i, 0 ≤ t i ∧ t i ≤ c.L/ε
  regular : Patch b φ ε T V
  strict : ∀ y, G y-ε^50/2 < T y
  present : ∀ z, Buffered G ε z → Below T z
  state : ∀ z, Buffered G ε z → ReferencePoint N b ε M H t V z
  tail : ∀ z, Below T z → c.D+2*z.1 < |z.2| → V z = background b
  continuous : Continuous (majorant ε M t)
  positive : ∀ u, 0 < majorant ε M t u
  integral : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ c.L/ε →
    (∫ w in u..v, majorant ε M t w) ≤ RegularCost.cost c.L M * (1+|Real.log ε|)
  power : ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ c.L/ε →
    ∀ f : ℝ → ℝ, IntervalIntegrable f volume u v → (∀ w ∈ Icc u v, f w ≤ majorant ε M t w) →
      Real.exp (∫ w in u..v, f w) ≤ (ε^n)⁻¹

variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ} {D : ℝ}

theorem reference_control (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (c : PlaneBounds) (hs : ∀ p y, c.D < |y| → φ p y = 0) (N : ℕ) :
    ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ p ρ t y x l R G U,
      PlaneResult (b p) (φ p) ε ρ c (timingData (hb p) (hm p)) t y x l R G U →
      ∃ T V, Reference N n (b p) (φ p) ε M H c t G T V := by
  obtain ⟨M,hM,H,hH,fees⟩ := reference_points hb hc hm hf c hs N
  have hL := c.positive.2.2.2.1
  obtain ⟨n,step⟩ := RegularCost.gronwall hL hM
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), ε^50/2 < c.s :=
    (continuousAt_id.pow 50 |>.div_const 2).eventually_lt continuousAt_const
      (by simpa using c.positive.2.1)
  refine ⟨M,hM,H,hH,n,?_⟩
  filter_upwards [fees,step,Ioo_mem_nhdsGT zero_lt_one,
    small.filter_mono nhdsWithin_le_nhds] with ε point price he le p ρ t y x l R G U h
  obtain ⟨T,V,v,more,here⟩ := h.lowered he.1 le.le
  have range (i) : 0 ≤ t i ∧ t i ≤ c.L/ε := ⟨(c.positive.2.1.trans (h.range i).1).le,(h.range i).2⟩
  have all := point p ρ t y x l R G U h T V v
  exact ⟨T,V,he,range,v,more,here,fun z hz => all _ (here _ hz) hz,
    fun _ hv => constant_tail (hb p) (hs p) v.1 v.2.2.1 v.2.2.2.1 hv,
    RegularCost.majorant_continuous he.1 M t,RegularCost.majorant_pos he.1 hM t,
    fun _ _ => RegularCost.subinterval he.1 he.2.le hL.le hM range,price _ range⟩

/-- The reference order may be selected after the geometric constants
once the compact family has been fixed. -/
theorem reference_family (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n))
    (hs : ∀ p y, D < |y| → φ p y = 0) :
    ∃ c : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ N : ℕ, ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ,
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ p,
    ∃ t y x l R G U T V,
      PlaneResult (b p) (φ p) ε ρ c (timingData (hb p) (hm p)) t y x l R G U ∧
      Reference N n (b p) (φ p) ε M H c t G T V := by
  obtain ⟨c,r,hr,get⟩ := plane_family hb hc hm hf hs
  have support (p y) : c.D < |y| → φ p y = 0 := by
    obtain ⟨e,he,sol⟩ := get r (right_mem_Ioc.mpr hr)
    obtain ⟨u,hu⟩ := nonempty_Ioo.mpr he
    obtain ⟨_,_,_,_,_,_,_,v⟩ := sol u hu p
    exact v.support y
  refine ⟨c,r,hr,?_⟩
  intro N
  obtain ⟨M,hM,H,hH,n,fee⟩ := reference_control hb hc hm hf c support N
  refine ⟨M,hM,H,hH,n,?_⟩
  intro ρ hρ
  obtain ⟨e,he,sol⟩ := get ρ hρ
  obtain ⟨e',he',ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 e from Ioo_mem_nhdsGT he).and fee)
  refine ⟨e',he',?_⟩
  intro ε hε p
  obtain ⟨small,get'⟩ := ok hε
  obtain ⟨t,y,x,l,R,G,U,v⟩ := sol ε small p
  obtain ⟨T,V,ref⟩ := get' p _ _ _ _ _ _ _ _ v
  exact ⟨t,y,x,l,R,G,U,T,V,v,ref⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.reference_control
#print axioms MHDFourCusp.MHD.General.reference_family
