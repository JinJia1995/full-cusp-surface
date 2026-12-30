import MHDFourCusp.GeneralPhysicalGeometry
import MHDFourCusp.FormationBall

/-!
# Read the Cauchy datum and the four cusps on the chosen state ball
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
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
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ l : ℝ}
    {τ x : Family → ℝ} {T Y : SurfaceData} {R : Height} {i j : Family}
    {φ : ℝ → State} {C : Set (PencilBounds × IncomingBounds)} {m N P : ℕ}
    {prior : Family → Family → Prop}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100

/-- Choose the state ball itself. The constants and the branches are fixed before
choosing the three-dimensional perturbation. All assertions use one solution. -/
theorem FormationBall.solve
    (h : FormationBall C m d d₀ τ x l N P β ε ρ φ prior)
    (hN : 3 ≤ N) (he : 0 < ε)
    (hood : Cauchy.Neighborhood (Metric.ball (background β) ρ)) :
    ∃ (b : Family → PencilBounds) (c : Family → IncomingBounds) (e : Family → PressureRows.Eigen),
    (∀ i, (b i,c i) ∈ C) ∧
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
        ∀ i, IncomingSurface m v i (b i) (c i) (e i) β ε (τ i-ε^50) (T i) (Y i) := by
  obtain ⟨b,c,e,mem,_,_,solve⟩ := h
  refine ⟨b,c,e,mem,?_⟩
  intro Z hZ ξ
  obtain ⟨smooth,per,div,get⟩ := solve Z hZ
  obtain ⟨_,_,_,_,_,_,ae,unique,_⟩ := CartesianEnergy.Sobolev.ball_data hN he hZ
  obtain ⟨v,T,Y,R,t,result,full,lo,hi,less,roof,cusps⟩ :=
    get _ hood.openSet (fun _ hu => (hood.safe hu).1) (Set.Subset.refl _)
  refine ⟨smooth,per,div,ae,unique,v,cauchy_value v,T,Y,R,t,result,full,lo,hi,
    result.disjoint,fun i j hij => result.gap (less i j hij),?_,roof,cusps⟩
  intro i y eq j earlier
  exact not_lt_of_ge (full.minimum.1 j y) ((less j i earlier y y).trans_eq eq.symm)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.FormationBall.solve
