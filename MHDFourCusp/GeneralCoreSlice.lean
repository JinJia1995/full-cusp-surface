import MHDFourCusp.GeneralCoreCover

/-!
# Exact first slab, all tying contacts, and fifth order regularity at the remaining points
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullAtlas (event)
open MHDFourCusp.Cauchy (Joined)
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B L s F c t δ H : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}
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

theorem Witness.first_slice (w : Witness a₀ τ x m₀ N q ε F p P φ ξ ρ d.W G V₀ v₀)
    (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (ref : General.Reference N n β φ ε B L d τ G T V₀)
    (ok : ExteriorReady β ρ L H ε) (fees : ∀ i, NearReady i (a₀.data i) ρ d.W ε)
    (hH : 0 ≤ H) (bounds : AwayBounds ε H x G V₀)
    (press : S ⊆ Ω) (hl : ε^50 < l) (hN : 21 ≤ N) :
    ∃ t, CompleteSlice v₀ w.time w.place t {z | ReachedAt 5 w.u β ρ v₀ z} ∧
      l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 := by
  obtain ⟨t,ht,low,top⟩ := w.surfaces.minimum plane.envelope.minimum.2
  obtain ⟨i,y,eq⟩ := low.2
  refine ⟨t,complete_slice ht low (fun _ hz => hz.1) ?_ ?_,?_,top⟩
  · intro j z
    have hit := (w.surfaces.chart j).vertical z
    exact ⟨hit.1,hit.2.1⟩
  · intro δ hd
    exact w.extra plane ref ok fees hH bounds press hl hN ht low top hd
  · linarith only [eq,plane.envelope.minimum.1 i,((w.surfaces.chart i).site.bounds y).1]

def regularSlice (v : Development (Cauchy.problem S g₀)) (β ρ : ℝ) : Set Point :=
  {z | z ∈ v.dom ∧ v.sol z ∈ Metric.closedBall (background β) (ρ/2) ∧
    (0 < clock z → ContDiffAt ℝ 5 v.sol z)}

theorem CompleteSlice.regular_at
    (h : CompleteSlice v T₂ X₂ t {z | ReachedAt 5 u β ρ v z}) :
    CompleteSlice v T₂ X₂ t (regularSlice v β ρ) := by
  refine ⟨h.positive,h.minimum,h.slab,h.missing,?_⟩
  intro z hz h₁ h₂
  have a : ReachedAt 5 u β ρ v z := h.regular z hz h₁ h₂
  exact ⟨a.1,a.2.1,fun ht => (a.2.2.2 ht).2.2.1⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Witness.first_slice
#print axioms MHDFourCusp.MHD.General.Comparison.CompleteSlice.regular_at
