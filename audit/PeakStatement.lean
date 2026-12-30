import MHDFourCusp

/-!
# Independent statements of the one-peak velocity results

The comparisons concern actual surfaces on a single greatest classical
development. The trace gives the physical velocity of the plane part.
All smallness conditions on that velocity are imposed before the free
three-dimensional perturbation in the open ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200
noncomputable section
namespace MHDFourCusp.MHD.General.PeakAudit
open Cusp Set SingleBump Comparison OnePeak
open FullBoundary (Development Greatest)
open FullAtlas (event)
open MHDFourCusp.Cauchy (SurfaceData Height Admissible under face contacts)
open CartesianEnergy.Sobolev (H representative embed surface)
open Bump (ψ q)
open scoped ContDiff
open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

variable {V W : ℝ → ℝ} {ε A ρ : ℝ} {m N L : ℕ} {post other : SurfaceData → Prop}

def Outcome (m N L : ℕ) (A ρ ε : ℝ) (V W : ℝ → ℝ) (post : SurfaceData → Prop) :=
  IsOpen (Metric.ball (0 : H N) (ε^L)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^L) ∧
  ∀ Z ∈ Metric.ball (0 : H N) (ε^L),
    let ξ := representative (embed N Z)
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∃ u : Development (Cauchy.problem (Metric.ball (background b₀) ρ)
        (cauchyDatum b₀ (Prescribed.pair ψ V) ε ξ)),
      (∀ w z, u.sol (event 0 w z) = background b₀ + Prescribed.acoustic (ε*ψ w) (W w) +
        ξ (Cartesian.joinSpace 2 (w,z))) ∧
      Greatest u ∧ Slab.Physical u ∧ (∀ z ∈ u.dom, 0 < u.sol z p) ∧
      ∃ (T X : SurfaceData) (R : Height) (t : ℝ),
        Admissible R ∧ under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts T X ∧
        CompleteSlice u T X t (regularSlice u b₀ ρ) ∧
        Pairwise (fun i j => Disjoint (surface T X i) (surface T X j)) ∧
        (∀ w z, event t w z ∉ u.dom ↔ ∃ i, t = T i z ∧ w = X i z) ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × FullCover.Angles => R z.1 z.2) ∧
        post T ∧ ∀ i, Compression u b₀ ε i (T i) (X i) ∧
          ∃ e t₀, Comparison.PhysicalChart m u i e A b₀ ε t₀ (T i) (X i)

private theorem read_result (a : Result m N L A ρ ε V post) (e : ∀ x, ε*V x = W x)
    (g : ∀ T, post T → other T) : Outcome m N L A ρ ε V W other := by
  refine ⟨a.1,a.2.1,?_⟩
  intro Z hZ
  obtain ⟨div,u,tr,pos,_,_,_,_,T,X,R,t,roof,sl,dis,miss,reg,ok,hit⟩ := a.2.2 Z hZ
  refine ⟨div,u,?_,roof.greatest,roof.physical,pos,T,X,R,t,roof.top,
    roof.below,roof.edge,sl,dis,miss,reg,g T ok,?_⟩
  · intro w z
    rw [tr,← e w,Prescribed.acoustic_split (ψ w),Prescribed.acoustic_split (ε*ψ w),
      smul_add,smul_smul,smul_smul]
  intro i
  obtain ⟨_,_,e,_,chart⟩ := hit i
  exact ⟨roof.pole i,e,_,chart⟩

def Supported (V : ℝ → ℝ) :=
  ContDiff ℝ ∞ V ∧ ∀ x, 9/10 < |x| → V x = 0

def Gaps (r : Rank) (c : ℝ) (T : SurfaceData) :=
  ∀ i j, r i < r j → ∀ z w, c < T j w - T i z

theorem fixed (m n : ℕ) (η : ℝ) (hη : 0 < η) (r : Rank) :
    ∃ V, Supported V ∧ (∀ k ≤ n, ∀ x, |iteratedDeriv k V x| < η) ∧
    ∃ c > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      Outcome (max m 16) N L A ρ ε V (fun w => ε*V w) (Gaps r (c/ε)) := by
  obtain ⟨V,v,small,c,hc,ρ₀,hρ,N₀,hN,go⟩ := formation_fixed m n hη r
  refine ⟨V,⟨v.smooth,v.off⟩,small,c,hc,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,run⟩ := all ρ hp
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε
  exact read_result (run ε hε) (fun _ => rfl) fun _ g i j l => (g i j l).gap

theorem offsets (m : ℕ) (d : Family → ℝ) :
    ∃ V₁ V₂, Supported V₁ ∧ Supported V₂ ∧
    ((d rightFast-d leftFast)/fast b₀ = (d rightSlow-d leftSlow)/slow b₀ → V₁ = 0) ∧
    ∃ D : ℝ, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      Outcome (max m 16) N L A ρ ε (path V₁ V₂ (Real.sqrt ε))
        (fun w => ε*Real.sqrt ε*V₁ w+ε^2*V₂ w) fun T =>
        (∀ i z, |T i z - (τ₀/ε+D+d i)| ≤ K*Real.sqrt ε) ∧
        ∀ i j, d i < d j → ∀ z w, (d j-d i)/2 < T j w-T i z := by
  obtain ⟨U,V,u,v,bal,D,K,hK,ρ₀,hρ,N₀,hN,go⟩ := formation_offsets m d
  refine ⟨U,V,⟨u.smooth,u.off⟩,⟨v.smooth,v.off⟩,bal,D,K,hK,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,run⟩ := all ρ hp
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε
  obtain ⟨eq,h⟩ := run ε hε
  exact read_result h eq fun _ g => ⟨g.1,fun i j lt => (g.2 i j lt).gap⟩

theorem all_orders (m : ℕ) : Fintype.card Rank = 24 ∧ ∀ r : Rank,
    ∃ V₁ V₂, Supported V₁ ∧ Supported V₂ ∧
    ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      Outcome (max m 16) N L A ρ ε (path V₁ V₂ (Real.sqrt ε))
        (fun w => ε*Real.sqrt ε*V₁ w+ε^2*V₂ w) (Gaps r (1/2)) := by
  obtain ⟨count,realize⟩ := formation_small m
  refine ⟨count,?_⟩
  intro r
  obtain ⟨U,V,u,v,_,_,_,ρ₀,hρ,N₀,hN,go⟩ := realize r
  refine ⟨U,V,⟨u.smooth,u.off⟩,⟨v.smooth,v.off⟩,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,run⟩ := all ρ hp
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε
  obtain ⟨eq,h⟩ := run ε hε
  exact read_result h eq fun _ g i j lt => (g.2 i j lt).gap

def Forward (p : Family → Fin 4) :=
  let seq := fun i j k l => p i < p j ∧ p j < p k ∧ p k < p l
  seq leftSlow rightSlow leftFast rightFast ∨
  seq leftSlow leftFast rightSlow rightFast ∨
  seq leftFast leftSlow rightSlow rightFast ∨
  seq leftFast leftSlow rightFast rightSlow ∨
  seq leftFast rightFast leftSlow rightSlow

def Listed (r : Rank) :=
  Forward r ∨
  (let seq := fun i j k l => r j < r i ∧ r k < r j ∧ r l < r k
   seq leftSlow rightSlow leftFast rightFast ∨
   seq leftSlow leftFast rightSlow rightFast ∨
   seq leftFast leftSlow rightSlow rightFast ∨
   seq leftFast leftSlow rightFast rightSlow ∨
   seq leftFast rightFast leftSlow rightSlow)

theorem ten_orders (m : ℕ) : Nat.card {r : Rank // Listed r} = 10 ∧
    ∀ r : Rank, Listed r →
    ∃ U, Supported U ∧
    (∀ η > (0:ℝ), ∃ e > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e,
      ∀ k ≤ 2, ∀ x, |iteratedDeriv k (ε • U) x| < η*Real.sqrt ε) ∧
    ∃ c > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) ε₀,
      Outcome (max m 16) N L A ρ ε (ε • U) (fun w => ε^2*U w) (Gaps r c) := by
  obtain ⟨count,realize⟩ := formation_ten m
  refine ⟨count,?_⟩
  intro r hr
  obtain ⟨U,u,_,low,c,hc,ρ₀,hρ,N₀,hN,go⟩ := realize r hr
  refine ⟨U,⟨u.smooth,u.off⟩,low,c,hc,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,run⟩ := all ρ hp
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε
  obtain ⟨eq,h⟩ := run ε hε
  exact read_result h eq fun _ g i j lt => (g i j lt).gap

def Separated (r : Rank) (h : ℝ) (T : SurfaceData) (y : Family → FullCover.Angles) :=
  ∀ i j, (r i).val+1 = (r j).val → h ≤ T j (y j)-T i (y i)

def Ctwo (U : ℝ → ℝ) (a : ℝ) := ∀ k ≤ 2, ∀ x, |iteratedDeriv k U x| < a

def Tests (V : ℝ → ℝ) (ε η h : ℝ) (T : SurfaceData) :=
  (∀ i z, |T i z - (τ₀/ε+μ i*deriv V (i.sign*q)/(ε*Hc*Bump.m^2)+shift₀ i)| < h) ∧
  (∀ y : Family → FullCover.Angles,
    |(T rightFast (y rightFast) - T leftFast (y leftFast))/fast b₀ -
     (T rightSlow (y rightSlow) - T leftSlow (y leftSlow))/slow b₀| < h) ∧
  (∀ r y, Separated r h T y → Listed r) ∧
  (Ctwo (ε • V) (η*ε^2) →
    (∀ z w, |T rightFast w - T leftFast z| < h ∧ |T rightSlow w - T leftSlow z| < h) ∧
    ∀ r y, ¬Separated r h T y)

theorem below {I : Type*} [TopologicalSpace I] [CompactSpace I]
    (m : ℕ) {V : I → ℝ → ℝ} {D : ℝ}
    (smooth : ∀ s, ContDiff ℝ ∞ (V s)) (supp : ∀ s x, D < |x| → V s x = 0)
    (jets : ∀ n, Continuous (fun z : I × ℝ => iteratedDeriv n (V z.1) z.2)) :
    ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∀ h > (0:ℝ), ∃ η > (0:ℝ), ∃ ε₀ ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s,
    Ctwo (ε • V s) (η*ε*Real.sqrt ε) →
      Outcome (max m 16) N L A ρ ε (V s) (fun w => ε*V s w) (Tests (V s) ε η h) := by
  obtain ⟨ρ₀,hρ,N₀,hN,go⟩ := formation_below m (V := V) (D := D) ⟨smooth,supp,jets⟩
  refine ⟨ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,get⟩ := all ρ hp
  refine ⟨A,hA,?_⟩
  intro h ph
  obtain ⟨η,hη,e,he,run⟩ := get h ph
  refine ⟨η,hη,e,he,?_⟩
  intro ε hε s low
  apply read_result (run ε hε s (.inl low)) (fun _ => rfl)
  intro T t
  refine ⟨?_,t.2⟩
  intro i z
  have eq : μ i*deriv (V s) (i.sign*q)/(ε*Hc*Bump.m^2) = first (V s) i/ε := by
    have h₁ := Hc_pos
    have h₂ := Bump.m_pos
    have h₃ := hε.1
    unfold first response a₀ peak
    field_simp
    ring
  rw [eq]
  exact t.1 i z

#print axioms fixed
#print axioms offsets
#print axioms all_orders
#print axioms ten_orders
#print axioms below

end MHDFourCusp.MHD.General.PeakAudit
end
