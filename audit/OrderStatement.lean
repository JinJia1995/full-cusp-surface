import MHDFourCusp

/-!
# Direct checks of the statement on all orderings in Section 7

Only the public root is imported. The pressure and velocity profiles,
location formula, separation of extreme times and first missing set are
given explicitly. The charts and the four surfaces in these inequalities
belong to the very development whose initial trace is asserted.
-/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 1200
noncomputable section
namespace MHDFourCusp.MHD.General.OrderAudit
open Cusp Set Prescribed Comparison
open FullBoundary (Development Greatest)
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData Height Admissible under face contacts)
open CartesianEnergy.Sobolev (H representative embed crossWave TransverseChange supported)
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {s : Schedule}
    {l : Layout I a} {A ε ρ : ℝ} {d : PlaneBounds} {r : Rank} {m k N : ℕ}
    {ξ : PressureEnergy.Space → State}

/-- Corrections depend on the two input functions and their prescribed labels. -/
def sigma (P V : ℝ → ℝ) (a α : Family → ℝ) (i : Family) :=
  α i * B 1 (pair P V) i (a i) + α i ^ 2 * Q 1 (pair P V) i (a i)

def Conclusion (P V : ℝ → ℝ) (a α : Family → ℝ) (r : Family ≃ Fin 4)
    (m : ℕ) (C A ρ ε : ℝ) (ξ : PressureEnergy.Space → State) : Prop :=
  let σ := sigma P V a α
  ∃ u : Development (Cauchy.problem (Metric.ball (background 1) ρ)
      (cauchyDatum 1 (pair P V) ε ξ)),
    (∀ w z, u.sol (event 0 w z) = background 1 + ε • acoustic (P w) (V w) +
      ξ (Cartesian.joinSpace 2 (w,z))) ∧
    Greatest u ∧ Slab.Physical u ∧ (∀ z ∈ u.dom, 0 < u.sol z p) ∧
    ∃ (T X : SurfaceData) (R : Height) (t : ℝ),
      Admissible R ∧ under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts T X ∧
      CompleteSlice u T X t (regularSlice u 1 ρ) ∧
      (∀ i z, |T i z - (α i/ε+σ i)| ≤ C*ε ∧
        |X i z - (i.c*α i/ε+(i.c*σ i+a i))| ≤ 3*C*ε) ∧
      (∀ i j, i.index < j.index → ∀ y z, 4/(5*ε) < X j z-X i y) ∧
      (∀ i j, r i < r j ↔ ∀ y z, T i y < T j z) ∧
      (∀ i j, r i < r j → ∃ y z, (∀ q, T i q ≤ T i y) ∧ (∀ q, T j z ≤ T j q) ∧
        delta r α/(2*ε) ≤ T j z-T i y ∧
        |(T j z-T i y) - ((α j-α i)/ε+σ j-σ i)| ≤ 2*C*ε) ∧
      (∃ z, t = T (r.symm 0) z) ∧
      (∀ w z, event t w z ∉ u.dom ↔ t = T (r.symm 0) z ∧ w = X (r.symm 0) z) ∧
      ∀ i, Compression u 1 ε i (T i) (X i) ∧
        ∃ e t₀, Comparison.PhysicalChart m u i e A 1 ε t₀ (T i) (X i)

private theorem read_solution (h : l.Solution s r m d A ρ ε ξ) :
    Conclusion (l.P s.1 (targets s)) (l.V s.1 (targets s)) a (targets s)
      r m (2*d.C+3) A ρ ε ξ := by
  obtain ⟨_,_,_,_,_,_,_,_,u,init,pos,T,X,R,t,roof,sl,_,_,_,loc,space,order,
    gap,hit,_,miss,_,incoming⟩ := h
  refine ⟨u,init,roof.greatest,roof.physical,pos,T,X,R,t,roof.top,roof.below,
    roof.edge,sl,fun i z => ⟨loc.time i z,loc.position i z⟩,space,order,gap,hit,miss,?_⟩
  intro i
  obtain ⟨_,_,e,_,chart⟩ := incoming i
  exact ⟨roof.pole i,e,_,chart⟩

/-- Intervals and labels can be fixed before all of the time choices.
Here k denotes the Sobolev index and n the power in the ball radius. -/
theorem arbitrary_order (hop : ∀ i, IsOpen (I i)) (ha : ∀ i, a i ∈ I i)
    (hb : ∀ i, I i ⊆ Ioo (-1) 1)
    (hd : ∀ i j, i ≠ j → Disjoint (I i) (I j)) :
    ∃ l : Layout I a,
      (∀ α β, l.P .pressure α = l.P .pressure β) ∧
      (∀ α β, l.V .velocity α = l.V .velocity β) ∧
      (∀ b α, ContDiff ℝ ∞ (l.P b α) ∧ ContDiff ℝ ∞ (l.V b α) ∧
        HasCompactSupport (l.P b α) ∧ HasCompactSupport (l.V b α) ∧
        tsupport (l.P b α) ∪ tsupport (l.V b α) ⊆ ⋃ i, I i) ∧
      ∀ m : ℕ, ∃ C > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ k₀ : ℕ, max m 16+11 ≤ k₀ ∧
      ∀ k ≥ k₀, ∃ N : ℕ, 0 < N ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∀ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ (r : Family ≃ Fin 4) (α : Family → ℝ),
        (∀ i, 19/20 ≤ α i ∧ α i ≤ 21/20) → StrictMono (α ∘ r.symm) →
        δ ≤ delta r α → ∀ b : Fixed, ∀ n ≥ N,
          (∀ Z ∈ Metric.ball (0 : H k) (ε^n),
            Conclusion (l.P b α) (l.V b α) a α r (max m 16) C A ρ ε
              (representative (embed k Z))) ∧
          IsOpen (Metric.ball (0 : ↥(supported k 1)) (ε^n)) ∧
          ∀ Z ∈ Metric.ball (0 : ↥(supported k 1)) (ε^n),
            let ξ := representative (embed k Z.val)
            (∀ z : PressureEnergy.Space, 1 < |z 0| →
              datum 1 (pair (l.P b α) (l.V b α)) ε ξ z = background 1) ∧
            Conclusion (l.P b α) (l.V b α) a α r (max m 16) C A ρ ε ξ := by
  obtain ⟨l,fixed,run⟩ := formation_orders hop ha hb hd
  refine ⟨l,fixed.pressure,fixed.velocity,fun b α =>
    ⟨(fixed.smooth b α).1,(fixed.smooth b α).2,(fixed.compact b α).1,
      (fixed.compact b α).2,fixed.support b α⟩,?_⟩
  intro m
  obtain ⟨d,ρ₀,hρ₀,k₀,hk₀,go⟩ := run m
  have hc := d.positive.2.2.2.2.2.2
  refine ⟨2*d.C+3,by positivity,ρ₀,hρ₀,k₀,hk₀,?_⟩
  intro k hk
  obtain ⟨N,hN,get⟩ := go k hk
  refine ⟨N,hN,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,all⟩ := get ρ hρ
  refine ⟨A,hA,?_⟩
  intro δ hd
  obtain ⟨ε₀,hε₀,balls⟩ := all δ hd
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he r α band order gap b n hn
  obtain ⟨_,_,solve,op,_,supportedSolve⟩ := balls ε he r α band order gap b n hn
  refine ⟨fun Z hZ => read_solution (l := l) (s := request b α band) (d := d) (r := r) (solve Z hZ),op,?_⟩
  intro Z hZ
  obtain ⟨_,outside,sol⟩ := supportedSolve Z hZ
  exact ⟨outside,read_solution (l := l) (s := request b α band) (d := d) (r := r) sol⟩

/-- The threshold precedes all 24 rankings. A single relative-ball
perturbation exhibits both transverse variations, with zero pressure
increment, across all of them. -/
theorem twenty_four (m : ℕ) :
    Fintype.card (Family ≃ Fin 4) = 24 ∧
    (∀ r : Rank, StrictMono (grid r ∘ r.symm) ∧ delta r (grid r) = 1/30) ∧
    ∃ C > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ k₀ : ℕ, max m 16+11 ≤ k₀ ∧
      ∀ k ≥ k₀, ∃ N : ℕ, 0 < N ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ n ≥ N,
        (∀ (b : Fixed) (r : Rank), ∀ Z ∈ Metric.ball (0 : H k) (ε^n),
          Conclusion (exampleLayout.P b (grid r)) (exampleLayout.V b (grid r))
            centers (grid r) r (max m 16) C A ρ ε (representative (embed k Z))) ∧
        let ξ := ε^(n+1) • crossWave
        ∃ Z ∈ Metric.ball (0 : H k) (ε^n), Z ≠ 0 ∧ Z ∈ supported k 1 ∧
          representative (embed k Z) = ξ ∧ (∀ z, ξ z p = 0) ∧
          ∀ (b : Fixed) (r : Rank),
            let P := exampleLayout.P b (grid r)
            let V := exampleLayout.V b (grid r)
            TransverseChange (fun z => background 1 + ε • acoustic (P 0) (V 0) +
              ξ (Cartesian.joinSpace 2 (0,z))) ∧
            Conclusion P V centers (grid r) r (max m 16) C A ρ ε ξ := by
  obtain ⟨count,_,strict,d,ρ₀,hρ₀,k₀,hk₀,go⟩ := formation_permutations m
  have hc := d.positive.2.2.2.2.2.2
  refine ⟨count,strict,2*d.C+3,by positivity,ρ₀,hρ₀,k₀,hk₀,?_⟩
  intro k hk
  obtain ⟨N,hN,get⟩ := go k hk
  refine ⟨N,hN,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,ε₀,hε₀,run⟩ := get ρ hρ
  refine ⟨A,hA,ε₀,hε₀,?_⟩
  intro ε he n hn
  obtain ⟨all,wave⟩ := run ε he
  obtain ⟨Z,mem,nz,supp,rep,pres,change⟩ := wave n hn
  refine ⟨fun b r Z hZ => read_solution (l := exampleLayout) (s := choice b r) (d := d) (r := r) ((all b r n hn).2.2.1 Z hZ),
    Z,mem,nz,supp,rep,pres,?_⟩
  intro b r
  exact ⟨(change b r).1,read_solution (l := exampleLayout) (s := choice b r) (d := d) (r := r) (change b r).2⟩

#print axioms arbitrary_order
#print axioms twenty_four

end MHDFourCusp.MHD.General.OrderAudit
end
