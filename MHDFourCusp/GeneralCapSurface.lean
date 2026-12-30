import MHDFourCusp.GeneralCapReady

/-!
# A limiting surface at a prescribed family inside the physical development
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

structure SurfaceAt (u : ∀ i, Development (Cauchy.problem S (g₁ i))) (β ε ρ W₁ : ℝ)
    (v : Development (Cauchy.problem S g₀)) (i : Family) (b : PencilBounds)
    (e : PressureRows.Eigen) (τ₀ X : ℝ) (S₁ : ℕ → Angles → ℝ) (Y₁ : ℕ → Angles → Point)
    (T₁ X₁ : Angles → ℝ) : Prop where
  start : 0 < τ₀-ε^50
  columns : Columns u β ρ v (τ₀-ε^50) ε X (windowWidth i b ε) (readings τ₀ ε S₁)
    (longitudes Y₁) T₁ X₁
  vertical : Vertical v e ε T₁ X₁
  located : Located ε τ₀ X T₁ X₁
  site : RoofSite ε W₁ τ₀ X (bandWidth i b ε) T₁ X₁

theorem SurfaceReady.surface (h : SurfaceReady i b₀ ρ W₁ ε)
    (a : CapBase u β ε ρ G v) (press : S ⊆ Ω)
    (p : ∀ j, MeasuredPencil (u j) i b₀ e β ε τ₀ X m₀ D₀ (S₁ j) (Y₁ j))
    (base : PlaneFlow.Slope G)
    (adm : Cauchy.Admissible (fun x _ => lowered G (ε^50/2) x))
    (flat : ∀ y, |y-X| ≤ W₁ → G y = τ₀) :
    SurfaceAt u β ε ρ W₁ v i b₀ e τ₀ X S₁ Y₁
      (value (readings τ₀ ε S₁)) (value (longitudes Y₁)) := by
  have col := h.columns.columns a press p base adm flat
  have rise := col.vertical press h.columns.pos h.pole p
  have loc := h.location (τ := τ₀) (x := X) (S₁ := S₁) (Y₁ := Y₁) (fun j => (p j).angles)
  exact ⟨(p 0).positive,col,rise,loc,h.lift,h.fit,loc.smooth,loc.position,
    col.periodic,loc.turn,col.time,col.place,fun z => loc.price z 1 (by decide)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.SurfaceReady.surface
