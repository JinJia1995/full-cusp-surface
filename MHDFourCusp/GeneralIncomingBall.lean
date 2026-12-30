import MHDFourCusp.GeneralFormationFirst
import MHDFourCusp.GeneralIncomingCover

/-!
# All incoming statements, regularity and first-slice conclusions for one greatest physical solution
-/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
open Cusp.FullBoundary
open CartesianEnergy.FiniteLimit (lowerDomain trace_box future along value words_regular finite_sub)
open PressureWord (step)
open PressureWord.Ordinary (all uniform_words)
variable {η : ℕ → Space → State} {S : Set State}
  {u : ∀ i, Development (Cauchy.problem S (cauchyDatum β φ ε (η i)))}
open CartesianEnergy.FiniteLimit (finer)
open CartesianEnergy.Sobolev (H words embed representative regularize regular_smooth
  regular_periods ball_data open_ball)
variable {ρ l A : ℝ} {t x : Family → ℝ}

open FullBoundary (Problem Development Greatest)
open CartesianEnergy.FiniteLimit (along value lowerDomain)
variable {ρ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
    {u : ∀ i, Development (Cauchy.problem S (g₁ i))}
    {v : Development (Cauchy.problem S g₀)} {W₀ : Cauchy.Height}
open PressureWord.Top.Joint.EntryEnergy (FourPencils FamilyBounds)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth coreWidth_pos)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData Admissible Height)
open CartesianEnergy.FiniteLimit (value)
variable {W₁ r₀ D₀ X τ₀ : ℝ} {m₀ : ℕ} {i : Family} {e : PressureRows.Eigen}
  {b₀ : PencilBounds} {a₀ : FamilyBounds β} {x : Family → ℝ}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {T₁ X₁ : Angles → ℝ}
open MHDFourCusp.Cauchy (contacts under face)
variable {A₁ : ℕ → Family → Angles → ℝ} {Z₁ : ℕ → Family → Angles → Point}
    {T₂ X₂ : SurfaceData} {l : ℝ} {d₀ : Family → Localization.Profile}
variable {V₀ : PlaneRays.Profile} {α : Family → ℝ}
  {v₀ : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}


open CartesianEnergy.Sobolev (H representative embed)
open MHDFourCusp.Cauchy (Joined)

variable {C : Set (PencilBounds × IncomingBounds)} {m : ℕ}

/-- The same choices work throughout the compatible open ball, including all
admissible state neighborhoods. They lie in a finite set fixed uniformly over
the whole parameter family before the amplitude is chosen. -/
def FormationBall (C : Set (PencilBounds × IncomingBounds)) (m : ℕ) (d : PlaneBounds) (d₀ : Family → Localization.Profile) (τ x : Family → ℝ) (l : ℝ)
    (N P : ℕ) (β ε ρ : ℝ) (φ : ℝ → State) (prior : Family → Family → Prop) : Prop :=
  ∃ (b : Family → PencilBounds) (c : Family → IncomingBounds) (e : Family → PressureRows.Eigen),
  (∀ i, (b i,c i) ∈ C) ∧
  IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
  ∀ Z ∈ Metric.ball (0 : H N) (ε^P),
    let ξ := representative (embed N Z)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∀ S : Set State, IsOpen S → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
      ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
        ∃ T X R s, RoofResult v β ε ρ d d₀ τ x T X R ∧
        CompleteSlice v T X s (regularSlice v β ρ) ∧ l-ε^50/2 ≤ s ∧ s ≤ l+ε^50 ∧
        (∀ i j, prior i j → ∀ y z, T i y < T j z) ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
        ∀ i, IncomingSurface m v i (b i) (c i) (e i) β ε (τ i-ε^50) (T i) (X i)

theorem SliceWitnessBall.formation (h : SliceWitnessBall a₀ τ x l (m+7) N q ε F p P φ ρ d.W G V₀)
    (hb : β ∈ fields) (pick : IncomingChoice C a₀ m ε)
    (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (he : ε ∈ Ioc 0 1) (small : 2*ε^16 < d.W) (speed : ∀ i, |(d₀ i).c| ≤ 2)
    {prior : Family → Family → Prop}
    (order : ∀ i j, prior i j → Compares (d₀ i) (d₀ j) (2*d.C+3) ε) :
    FormationBall C m d d₀ τ x l N P β ε ρ φ prior := by
  choose c mem ready orient using pick
  refine ⟨a₀.data,c,a₀.branch,mem,h.1,h.2.1,?_⟩
  intro Z hZ
  obtain ⟨smooth,per,div,get⟩ := h.2.2 Z hZ
  refine ⟨smooth,per,div,?_⟩
  intro S op press wide
  obtain ⟨v,cl,_,w,t,full,lo,hi⟩ := get S op press wide
  have result := w.roof_result cl plane he small speed
  have surfaces (i) :
      IncomingSurface m v i (a₀.data i) (c i) (a₀.branch i) β ε (τ i-ε^50) (w.time i) (w.place i) :=
    ready i hb press (a₀.bound i) (a₀.plane i _ (Metric.mem_closedBall_self (a₀.positive i).le))
      (orient i) (w.surfaces.chart i) (fun j => (w.pencils j).get i)
  have roof : ContDiff ℝ (m+1 : ℕ) G :=
    plane.envelope.graph.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  exact ⟨v,_,_,_,t,result,full.regular_at,lo,hi,fun i j before => result.precedes (order i j before),
    commonRoof.smooth roof (fun i => (surfaces i).smooth.1) (fun i => (surfaces i).smooth.2),surfaces⟩

theorem FormationBall.reorder {prior next : Family → Family → Prop}
    (h : FormationBall C m d d₀ τ x l N P β ε ρ φ prior)
    (order : ∀ i j, next i j → Compares (d₀ i) (d₀ j) (2*d.C+3) ε) :
    FormationBall C m d d₀ τ x l N P β ε ρ φ next := by
  obtain ⟨b,c,e,mem,h⟩ := h
  refine ⟨b,c,e,mem,h.1,h.2.1,?_⟩
  intro Z hZ
  obtain ⟨smooth,per,div,get⟩ := h.2.2 Z hZ
  refine ⟨smooth,per,div,?_⟩
  intro S op press wide
  obtain ⟨v,T,X,R,t,result,full,lo,hi,_,rest⟩ := get S op press wide
  exact ⟨v,T,X,R,t,result,full,lo,hi,fun i j before => result.precedes (order i j before),rest⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.SliceWitnessBall.formation
#print axioms MHDFourCusp.MHD.General.Comparison.FormationBall.reorder
