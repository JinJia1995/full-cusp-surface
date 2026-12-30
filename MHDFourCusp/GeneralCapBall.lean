import MHDFourCusp.GeneralCapWitness

/-!
# The four-surface result on the whole Hilbert ball
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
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

def WitnessBall (v₀ : FamilyBounds β) (t x : Family → ℝ) (n₀ N q : ℕ)
    (ε F : ℝ) (p P : ℕ) (φ : ℝ → State) (ρ W₁ : ℝ) (G : ℝ → ℝ) (W₀ : PlaneRays.Profile) : Prop :=
  IsOpen (Metric.ball (0 : H N) (ε^P)) ∧ (0 : H N) ∈ Metric.ball (0 : H N) (ε^P) ∧
  ∀ X ∈ Metric.ball (0 : H N) (ε^P),
    let ξ := representative (embed N X)
    ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
    (∀ z, Divergence.datumDiv ξ z = 0) ∧
    ∀ S : Set State, IsOpen S → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
      ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
        Classical (N-4) (mixedExponent N q) ε β φ ξ ρ G W₀ v ∧
        MixedClose (N-4) q ε G W₀ v.sol ∧
        Nonempty (Witness v₀ t x n₀ N q ε F p P φ ξ ρ W₁ G W₀ v)

theorem MeasuredBall.witness (h : MeasuredBall a₀ τ x m₀ N q ε F p P φ ρ G V₀)
    (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (ref : General.Reference N n β φ ε B L d τ G T V₀)
    (hL : 0 < L) (hN : 15 ≤ N) (hβ : β ∈ fields)
    (hρ : 0 < ρ) (safe : Slab.Safe ρ)
    (small : 2*ε^50 < d.s) (ready : ∀ i, SurfaceReady i (a₀.data i) ρ d.W ε) :
    WitnessBall a₀ τ x m₀ N q ε F p P φ ρ d.W G V₀ := by
  refine ⟨h.1,h.2.1,?_⟩
  intro X hX
  obtain ⟨smooth,per,div,use⟩ := h.2.2 X hX
  refine ⟨smooth,per,div,?_⟩
  intro S op press wide
  obtain ⟨v,cl,close,pencils⟩ := use S op press wide
  exact ⟨v,cl,close,pencils.witness cl plane ref hL hN hβ hρ safe press wide small ready⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.MeasuredBall.witness
