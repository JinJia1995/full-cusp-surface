import MHDFourCusp.FormationStatement
import MHDFourCusp.FormationBall
import MHDFourCusp.FormationIncoming

/-!
# Formation for the fixed plane example in a finite Sobolev open ball

Given the requested order k₀, the terminal labels are Cⁿ and the time,
position, roof and pulled back fields are Cⁿ⁺¹ with n ≥ k₀. The
quantitative estimates through order ten hold for the same witnesses.
The plane times and positions are chosen before the perturbation and are actual
singularities of the plane development. No compact support assumption
or smooth approximation hypothesis is imposed on a member of the ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 19000000
set_option maxRecDepth 19500
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory Regional FullBoundary FiniteLimit
open FullAtlas (event)
open FullCover (Angles)
open PressureEnergy (Point Space)
open PressureWord.Top.Joint.Fiber (Budget)
open Terminal.EntranceCell.OrderChoice.Setup (curvatureCost curvatureCost_pos limitTime limitPlace)
open MHDFourCusp.Cauchy (Height SurfaceData TorusPeriodic)
open scoped ContDiff

def fixedProblem (r ε : ℝ) (ξ : Space → State) : Problem 2 State :=
  MHDFourCusp.Cauchy.problem (Metric.ball rest r) (MHDFourCusp.Cauchy.initial ε (asDatum ξ))

def Realized (r ε : ℝ) (c : FourBounds) (τ x : Family → ℝ) (ξ : Space → State) : Prop :=
  ∃ (u : Development (fixedProblem r ε ξ)) (T Y : SurfaceData) (R : Height) (t : ℝ),
    (∀ s z, u.sol (event 0 s z) =
      rest + ε • MHD.profile s + ξ (Cartesian.joinSpace 2 (s,z))) ∧
    Formed u c ε τ x T Y R t

theorem initial_value {r ε : ℝ} {ξ : Space → State} (u : Development (fixedProblem r ε ξ))
    (s : ℝ) (z : Angles) :
    u.sol (event 0 s z) = rest + ε • MHD.profile s + ξ (Cartesian.joinSpace 2 (s,z)) :=
  (u.trace _ (FullAtlas.time_event _ _ _)).trans (MHDFourCusp.Cauchy.initial_value _ _ _ _)

/-- Finite Hilbert regularity, four disjoint incoming surfaces,
the exact first slice and all physical laws on one greatest domain.
The estimate in Expansion uses the sum of the eleven suprema. -/
theorem formation_fixed (k₀ : ℕ) :
    ∃ N₀ ≥ k₀, 19 ≤ N₀ ∧ ∃ r > (0:ℝ),
    MHDFourCusp.Cauchy.Neighborhood (Metric.ball rest r) ∧ Spacelike r ∧
    ∃ (c : FourBounds) (D s : ℝ) (C : Family → ℝ), k₀ ≤ c.order ∧
    ∀ N ≥ N₀, ∃ P > (0:ℕ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo 0 ε₀,
    ∃ τ x : Family → ℝ,
      (∃ T U a d, PlaneConclusion ε 1 D s C T U τ a x d) ∧
      IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
      ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
        let ξ := representative (embed N Z)
        ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
        (∀ z, Divergence.datumDiv ξ z = 0) ∧ ξ =ᵐ[volume] lift (embed N Z) ∧
        (∀ f, Continuous f → f =ᵐ[volume] lift (embed N Z) → f = ξ) ∧
        Realized r ε c τ x ξ := by
  obtain ⟨p,b,n,hn,hk,r,c',slack,ball,hood,space,_,_,_,_,_,
    A,H₀,K,L,H₁,V,positive,all⟩ := formation_incoming k₀
  have pos : 0 < PlaneEndpoint.budget p.C+3 := add_pos (PlaneEndpoint.budget_pos _) (by norm_num)
  let c : FourBounds :=
    ⟨max 21 k₀,by omega,PlaneEndpoint.budget p.C+3,b,curvatureCost,p.entranceCharge,A,H₀,K,L,H₁,V,
      pos,fun i => ⟨curvatureCost_pos i,positive i⟩⟩
  refine ⟨n+4,by omega,by omega,r,ball.pos.trans slack,hood,space,c,p.D,p.r,p.C,le_max_right _ _,?_⟩
  intro N hN
  obtain ⟨F,p₀,P,P₁,_,hP,solve⟩ := all N hN (320+206*n) le_rfl
  obtain ⟨ε₀,hε₀,take⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp solve
  refine ⟨P,hP,ε₀,hε₀,?_⟩
  intro ε he
  obtain ⟨T,U,τ,a,x,d₀,cell,_,get⟩ := take he
  obtain ⟨op,zero,_⟩ := open_ball (N := N) (by omega) he.1 P
  refine ⟨τ,x,⟨T,U,a,d₀,cell.plane⟩,op,zero,?_⟩
  intro Z hZ ξ
  obtain ⟨weak,div,small,reg,per,mag,ae,uniq,_⟩ := ball_data (by omega) he.1 hZ
  refine ⟨reg,per,mag,ae,uniq,?_⟩
  obtain ⟨_,v,d,_,_,_,_,_,S,Y,_,_,_,_,
    u,ug,ud,_,_,physical,roof,smooth,inside,front,out,onGraph,field,ord,first,angles,inc,charts⟩ :=
      get (words Z.val) weak div small
  let time := limitTime ε τ S
  let place := limitPlace Y
  have expansion (i : Family) : Expansion i ε c.B (τ i) (x i) (time i) (place i) := angles i
  have periodic (i : Family) : TorusPeriodic (time i) := (charts i).2.1
  have cusps (i) : CuspSurface u i c ε (τ i-ε^50) (time i) (place i) := by
    obtain ⟨start,_,_,_,columns⟩ := charts i
    refine cusp_surface he.1 start (expansion i).1 (periodic i) (expansion i).periodic ?_ (inc i)
    intro z
    obtain ⟨live,_,_,_,edge,missing,pole,grad,_⟩ := columns z
    exact ⟨live,edge,missing,pole,grad⟩
  have base : ContDiff ℝ (↑(c.order+1 : ℕ) : WithTop ℕ∞) T :=
    cell.plane.tops.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  have span (i) : ContDiff ℝ (↑(c.order+1 : ℕ) : WithTop ℕ∞) (fun z => time i z-(τ i-ε^50)) :=
    (cusps i).smooth.1.sub contDiff_const
  obtain ⟨t,ht,minimal,fast,best,slice,through⟩ := first
  refine ⟨u,time,place,_,t,initial_value u,
    ug,ud,physical,⟨roof,
      MHDFourCusp.Cauchy.CuspRoof.smooth base span (fun i => (cusps i).smooth.2),inside,front,out,onGraph,?_⟩,
    ordered ord periodic (fun i => (expansion i).1),
    ⟨ht,minimal,fast,best,slice,?_⟩,expansion,cusps⟩
  · intro z hz pos
    exact ((field z hz).2.2.2.1 pos).1
  · intro z hz le miss
    obtain ⟨live,_,_,_,later⟩ := through z hz le miss
    exact ⟨live,fun pos => (later pos).1⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.formation_fixed
