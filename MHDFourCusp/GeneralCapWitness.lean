import MHDFourCusp.GeneralCapFour

/-!
# The same smooth sequence, limiting surfaces and physical solution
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

structure Witness (a : FamilyBounds β) (τ x : Family → ℝ) (m₀ N q : ℕ) (ε F : ℝ)
    (p P : ℕ) (φ : ℝ → State) (ξ : Space → State) (ρ W₁ : ℝ)
    (G : ℝ → ℝ) (V₀ : PlaneRays.Profile)
    (v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))) where
  η : ℕ → Space → State
  init : ∀ z, Tendsto (fun j => η j z) atTop (𝓝 (ξ z))
  data : ∀ j, Localized (η j) ∧ SmallData N P ε (η j) ∧ (∀ z, Divergence.datumDiv (η j) z = 0)
  u : ∀ j, Development (Cauchy.problem S (cauchyDatum β φ ε (η j)))
  arr : ∀ j, Arrival N (mixedExponent N q) ε F p β φ (η j) (ρ/2) G V₀ (u j)
  close : ∀ j, MixedClose (N-4) q ε G V₀ (u j).sol
  pencils : ∀ j, FourPencils (u j) a ε τ x m₀
  base : CapBase u β ε ρ G v
  time : SurfaceData
  place : SurfaceData
  surfaces : FourSurfaces u v a ε ρ W₁ G τ x (fun j => (pencils j).T) (fun j => (pencils j).Y)
    time place

theorem WithPencils.witness (h : WithPencils a₀ τ x m₀ N q ε F p P φ ξ ρ G V₀ v₀)
    (cl : Classical (N-4) (mixedExponent N q) ε β φ ξ ρ G V₀ v₀)
    (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (ref : General.Reference N n β φ ε B L d τ G T V₀)
    (hL : 0 < L) (hN : 15 ≤ N) (hβ : β ∈ fields)
    (hρ : 0 < ρ) (safe : Slab.Safe ρ)
    (press : S ⊆ Ω) (wide : Metric.ball (background β) ρ ⊆ S)
    (small : 2*ε^50 < d.s) (ready : ∀ i, SurfaceReady i (a₀.data i) ρ d.W ε) :
    Nonempty (Witness a₀ τ x m₀ N q ε F p P φ ξ ρ d.W G V₀ v₀) := by
  obtain ⟨η,init,data,u,appr,_⟩ := h
  have arr := fun j => (appr j).1
  let pencils := fun j => _root_.Classical.choice (appr j).2.2
  obtain ⟨i,eq⟩ := plane.envelope.minimum.2
  have floor := small.trans ((plane.range i).1.trans_eq eq.symm)
  have hl : ε^50 < l := by linarith only [floor,pow_pos ref.amplitude.1 50]
  have base := cap_base ref arr cl hL.le hN hβ plane.envelope.graph.smooth.continuous
    (lowered_admissible plane.envelope hl) hρ safe init wide
  have all := base.four press plane floor ref.amplitude.1 ready pencils
  exact ⟨⟨η,init,data,u,arr,fun j => (appr j).2.1,pencils,base,_,_,all⟩⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.WithPencils.witness
