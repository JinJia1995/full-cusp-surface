import MHDFourCusp.GeneralPhysicalChart
import MHDFourCusp.GeneralPhysicalBall

/-!
# Simultaneous charts on the full compatible Sobolev ball
-/
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureEnergy (Point Space)
open MHDFourCusp.Cauchy (SurfaceData Height TorusPeriodic)
open PressureWord.Top.Joint.Fiber (PencilBounds coreWidth coreWidth_pos)
open CartesianEnergy.Sobolev (H embed representative lift surface)
open scoped ContDiff
open CartesianEnergy.FiniteLimit
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ l : ℝ}
    {τ x : Family → ℝ} {T Y : SurfaceData} {R : Height} {i j : Family}
    {φ : ℝ → State} {C : Set (PencilBounds × IncomingBounds)} {m N P : ℕ}
    {prior : Family → Family → Prop}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100

/-- Forgetting the chart retains exactly the physical estimates of the
formation theorem, with the same constant and the same incoming path. -/
theorem PhysicalChart.limits {e : PressureRows.Eigen} {A t₀ : ℝ} {f g₀ : FullCover.Angles → ℝ}
    (h : PhysicalChart m v i e A β ε t₀ f g₀) :
    PhysicalLimits v i e A β ε t₀ f g₀ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,jet⟩ := h
  intro z
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,xc,law,_⟩ := jet z
  obtain ⟨tr,grad,_,pole,reg,col,_⟩ := law
  obtain ⟨nz,_,hu,fam,_,_,lo,hi,_,gen,angle,_,_,_,limit,minimal⟩ := pole
  exact ⟨_,_,_,xc,tr,grad,col,nz,hu,reg,fam,lo,hi,gen,angle,limit,minimal⟩

/-- The same Sobolev ball, recording the actual chart derivatives in each
of the four conclusions. Constants and eigenfields precede the perturbation. -/
def ChartBall (A : ℝ) (m : ℕ) (d : PlaneBounds) (d₀ : Family → Localization.Profile)
    (τ x : Family → ℝ) (l : ℝ) (N P : ℕ) (β ε ρ : ℝ) (φ : ℝ → State)
    (prior : Family → Family → Prop) : Prop :=
  ∃ (b : Family → PencilBounds) (c : Family → IncomingBounds) (e : Family → PressureRows.Eigen),
    IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
    ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
      let ξ := representative (embed N Z)
      ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
      (∀ z, Divergence.datumDiv ξ z = 0) ∧ ξ =ᵐ[volume] lift (embed N Z) ∧
      (∀ f, Continuous f → f =ᵐ[volume] lift (embed N Z) → f = ξ) ∧
      ∃ v : Development (Cauchy.problem (Metric.ball (background β) ρ) (cauchyDatum β φ ε ξ)),
      (∀ s z, v.sol (event 0 s z) = background β + ε • φ s + ξ (Cartesian.joinSpace 2 (s,z))) ∧
      ∃ T Y R t, RoofResult v β ε ρ d d₀ τ x T Y R ∧
        CompleteSlice v T Y t (regularSlice v β ρ) ∧ l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
        Pairwise (fun i j => Disjoint (surface T Y i) (surface T Y j)) ∧
        (∀ i j, prior i j → ∃ y z, (∀ w, T i w ≤ T i y) ∧ T i y < T j z ∧ (∀ w, T j z ≤ T j w)) ∧
        (∀ i y, t = T i y → ∀ j, ¬prior j i) ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
        ∀ i, IncomingSurface m v i (b i) (c i) (e i) β ε (τ i-ε^50) (T i) (Y i) ∧
          PhysicalChart m v i (e i) A β ε (τ i-ε^50) (T i) (Y i)

theorem FormationBall.charts {A : ℝ}
    (h : FormationBall C m d d₀ τ x l N P β ε ρ φ prior)
    (cost : UniformBounds C A) (hb : β ∈ fields) (hN : 3 ≤ N) (he : 0 < ε)
    (hood : Cauchy.Neighborhood (Metric.ball (background β) ρ)) :
    ChartBall A m d d₀ τ x l N P β ε ρ φ prior := by
  obtain ⟨b,c,e,mem,solve⟩ := h.solve hN he hood
  obtain ⟨_,_,_,_,op,zero,_⟩ := h
  refine ⟨b,c,e,op,zero,?_⟩
  intro Z hZ
  obtain ⟨sm,per,div,ae,uniq,v,trace,T,Y,R,t,roof,slice,lo,hi,disj,lt,first,reg,hits⟩ := solve Z hZ
  exact ⟨sm,per,div,ae,uniq,v,trace,T,Y,R,t,roof,slice,lo,hi,disj,lt,first,reg,
    fun i => ⟨hits i,(hits i).physical_chart hb he cost (mem i)
      (roof.location i).smooth⟩⟩

theorem ChartBall.physical {A : ℝ}
    (h : ChartBall A m d d₀ τ x l N P β ε ρ φ prior) :
    PhysicalBall A m d d₀ τ x l N P β ε ρ φ prior := by
  obtain ⟨b,c,e,op,zero,solve⟩ := h
  refine ⟨b,c,e,op,zero,?_⟩
  intro Z hZ
  obtain ⟨sm,per,div,ae,uniq,v,trace,T,Y,R,t,roof,slice,lo,hi,disj,lt,first,reg,hits⟩ := solve Z hZ
  exact ⟨sm,per,div,ae,uniq,v,trace,T,Y,R,t,roof,slice,lo,hi,disj,lt,first,reg,
    fun i => ⟨(hits i).1,(hits i).2.limits⟩⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.PhysicalChart.limits
#print axioms MHDFourCusp.MHD.General.Comparison.FormationBall.charts
#print axioms MHDFourCusp.MHD.General.Comparison.ChartBall.physical

