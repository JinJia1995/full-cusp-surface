import MHDFourCusp.GeneralPhysicalCompare

/-!
# Two perturbations with no assumption of a unique minimizing family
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

open CartesianEnergy.Sobolev (normTen)

/-- Two arbitrary members of one ball. If the first family changes, we
compare the positions only within a given family. All ties are retained. -/
theorem PhysicalBall.pair {A : ℝ}
    (h : PhysicalBall A m d d₀ τ x l N P β ε ρ φ prior)
    {Z Z' : H N} (hz : Z ∈ Metric.ball (0 : H N) (ε^P))
    (hz' : Z' ∈ Metric.ball (0 : H N) (ε^P)) :
    let prob := fun Q₀ : H N => Cauchy.problem (Metric.ball (background β) ρ)
      (cauchyDatum β φ ε (representative (embed N Q₀)))
    ∃ (v : Development (prob Z)) (w : Development (prob Z')), ∃ T Y R t T' Y' R' t',
      RoofResult v β ε ρ d d₀ τ x T Y R ∧ CompleteSlice v T Y t (regularSlice v β ρ) ∧
      RoofResult w β ε ρ d d₀ τ x T' Y' R' ∧ CompleteSlice w T' Y' t' (regularSlice w β ρ) ∧
      |t-t'| ≤ 3*ε^50/2 ∧
      (∀ i, normTen (fun y => T i y-T' i y) + normTen (fun y => Y i y-Y' i y) ≤ 44*ε^16 ∧
        ∀ y z, |Y i y-Y' i z| ≤ 2*ε^16) ∧
      ∀ i y, t = T i y ∨ t' = T' i y → τ i ≤ l+3*ε^50/2 ∧ ∀ j, ¬prior j i := by
  obtain ⟨b,c,e,_,_,get⟩ := h
  obtain ⟨_,_,_,_,_,v,_,T,Y,R,t,hv,sl,lo,hi,_,_,first,_,hit⟩ := get _ hz
  obtain ⟨_,_,_,_,_,w,_,T',Y',R',t',hw,sl',lo',hi',_,_,first',_,hit'⟩ := get _ hz'
  refine ⟨v,w,T,Y,R,t,T',Y',R',t',hv,sl,hw,sl',?_,
    fun i => (hv.location i).pair (hw.location i),?_⟩
  · rw [abs_le]
    constructor <;> linarith only [lo,hi,lo',hi']
  intro i y eq
  rcases eq with h | h
  · exact ⟨(hit i).1.first_window hi h,first i y h⟩
  · exact ⟨(hit' i).1.first_window hi' h,first' i y h⟩

theorem RoofResult.first_unique {w : Development (Cauchy.problem S g)}
    {ε' ρ' t t' : ℝ} {d' : PlaneBounds} {d₀' : Family → Localization.Profile}
    {τ' x' : Family → ℝ} {T' Y' : SurfaceData} {R' : Height}
    (h : RoofResult v β ε ρ d d₀ τ x T Y R)
    (k : RoofResult w β ε' ρ' d' d₀' τ' x' T' Y' R')
    (p : CompleteSlice v T Y t (regularSlice v β ρ))
    (q : CompleteSlice w T' Y' t' (regularSlice w β ρ')) : t = t' := by
  have hv := p.slab
  have hw := q.slab
  rw [h.domain] at hv
  rw [k.domain] at hw
  exact hv.unique hw

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.PhysicalBall.pair
#print axioms MHDFourCusp.MHD.General.Comparison.RoofResult.first_unique
