import MHDFourCusp.OrderRanking
import MHDFourCusp.OrderFormation
import MHDFourCusp.OrderFixedSites

/-!
# Section 7: the prescribed permutation and the twenty-four orders
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)

/-- Both experiments use the same intervals and labels. In each experiment
the selected component is unchanged for the entire set of prescriptions. -/
structure Layout.Pairs : Prop where
  pressure : ∀ α β, l.P .pressure α = l.P .pressure β
  velocity : ∀ α β, l.V .velocity α = l.V .velocity β
  smooth : ∀ b α, ContDiff ℝ ∞ (l.P b α) ∧ ContDiff ℝ ∞ (l.V b α)
  compact : ∀ b α, HasCompactSupport (l.P b α) ∧ HasCompactSupport (l.V b α)
  support : ∀ b α, tsupport (l.P b α) ∪ tsupport (l.V b α) ⊆ ⋃ i, I i
  zero : ∀ b α i, l.P b α (a i) = 0 ∧ l.V b α (a i) = 0
  test : ∀ b α, (∀ i, Band (α i)) → InitialTest (background 1) (l.profile b α) a α

theorem Layout.pairs : l.Pairs :=
  ⟨l.pressure_fixed,l.velocity_fixed,fun _ _ => ⟨l.mix_smooth _,l.mix_smooth _⟩,
    fun _ _ => ⟨l.mix_compact _,l.mix_compact _⟩,l.pair_support,l.zero_pair,l.initial⟩

/-- A threshold for all pairs separated by δ also works for a schedule
with a larger minimum gap Δ. Recover the factor Δ, even at different
extremizing angles, from the strict estimate for this particular pair. -/
theorem SurfaceOrder.increase_margin {C ε δ Δ t : ℝ} {α σ : Family → ℝ}
    {T X : Cauchy.SurfaceData}
    (h : SurfaceOrder C ε δ a α σ T X t) (he : 0 < ε) (hle : δ ≤ Δ) :
    SurfaceOrder C ε Δ a α σ T X t := by
  refine ⟨h.location,h.space,fun i j hij => h.times i j (hle.trans hij),?_,
    fun i y e j => (h.first i y e j).trans_le hle⟩
  intro i j hij
  obtain ⟨y,z,hi,hj,_,err⟩ := h.extrema i j (hle.trans hij)
  exact ⟨y,z,hi,hj,(div_le_div_of_nonneg_right hij (by positivity : 0 ≤ 2*ε)).trans
    (h.times i j (hle.trans hij) y z).le,err⟩

/-- Keep the very same solutions, planes, charts and ball while increasing
the required gap. No new smallness choice is made here. -/
theorem Layout.Realizes.increase_margin {l : Layout I a} {s : Schedule}
    {m N P : ℕ} {d : PlaneBounds} {A ρ δ Δ ε : ℝ}
    (h : l.Realizes s m N P d A ρ δ ε) (he : 0 < ε) (hle : δ ≤ Δ) :
    l.Realizes s m N P d A ρ Δ ε := by
  obtain ⟨τ,y,x,t₀,R,G,U,plane,b,c,e,run⟩ := h
  refine ⟨τ,y,x,t₀,R,G,U,plane,b,c,e,?_⟩
  intro Q hQ
  obtain ⟨op,mem,solve⟩ := run Q hQ
  refine ⟨op,mem,?_⟩
  intro Z hZ
  obtain ⟨sm,per,div,ae,uniq,v,trace,T,Y,S,t,roof,slice,lo,hi,disj,ord,reg,hits⟩ :=
    solve Z hZ
  exact ⟨sm,per,div,ae,uniq,v,trace,T,Y,S,t,roof,slice,lo,hi,disj,
    ord.increase_margin he hle,reg,hits⟩

/-- Any four disjoint open neighborhoods of the prescribed labels will do.
Only the small-amplitude threshold needs the minimum time difference. -/
theorem prescribed_orders (ho : ∀ i, IsOpen (I i)) (ha : ∀ i, a i ∈ I i)
    (hb : ∀ i, I i ⊆ Ioo (-1) 1) (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j)) :
    ∃ l : Layout I a, l.Pairs ∧ ∀ m : ℕ,
      ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
        ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
          ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
          ∀ (r : Rank) (α : Family → ℝ) (h : ∀ i, Band (α i)), Strict r α →
            δ ≤ delta r α → ∀ b : Fixed,
            l.Realizes (request b α h) (max m 16) N P d A ρ (delta r α) ε := by
  obtain ⟨l⟩ := layout_exists ho ha hb hd
  refine ⟨l,l.pairs,?_⟩
  intro m
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := l.uniform m
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,run⟩ := get ρ hρ
  refine ⟨A,hA,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,all⟩ := run δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he r α h _ hle b
  exact (all ε he (request b α h)).increase_margin he.1 hle

/-- One choice of sites and one threshold for all twenty-four permutations,
with either pressure or longitudinal velocity fixed throughout. -/
theorem all_orders (m : ℕ) :
    Fintype.card Rank = 24 ∧ exampleLayout.Pairs ∧
    (∀ r, Strict r (grid r) ∧ delta r (grid r) = 1/30) ∧
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ (b : Fixed) (r : Rank),
          exampleLayout.Realizes (request b (grid r) (grid_band r)) (max m 16) N P d A ρ (1/30) ε := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := exampleLayout.uniform m
  refine ⟨rank_count,exampleLayout.pairs,fun r => ⟨grid_strict r,grid_delta r⟩,
    d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,run⟩ := get ρ hρ
  obtain ⟨ε₀,hε₀,all⟩ := run (1/30) (by norm_num)
  exact ⟨A,hA,ε₀,hε₀,fun ε he b r => all ε he (request b (grid r) (grid_band r))⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.pairs
#print axioms MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.increase_margin
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.Realizes.increase_margin
#print axioms MHDFourCusp.MHD.General.Prescribed.prescribed_orders
#print axioms MHDFourCusp.MHD.General.Prescribed.all_orders
