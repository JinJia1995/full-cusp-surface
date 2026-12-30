import MHDFourCusp.GeneralCoreMinimum

/-!
# Analytic coverage under the four ledges on one physical development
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

theorem Witness.windows (w : Witness a₀ τ x m₀ N q ε F p P φ ξ ρ d.W G V₀ v₀)
    (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (ok : ExteriorReady β ρ L H ε) (fees : ∀ i, NearReady i (a₀.data i) ρ d.W ε)
    (press : S ⊆ Ω) (low : Joined.Minimum w.time t) (hd : 0 < δ) :
    ∀ i, CoreWindow w.u β ρ ε (x i) t δ G (w.time i) (w.place i) := by
  obtain ⟨_,_,a,ha,restart,_⟩ := ok
  intro i
  exact (fees i).window w.base.pos (fun j => (w.pencils j).get i) press w.base.wide
    (w.surfaces.chart i) (fun j => (w.arr j).greatest) (fun j => (w.arr j).physical)
    ha restart (plane.envelope.graph.plateau i) (low.1 i) hd

theorem Witness.extra (w : Witness a₀ τ x m₀ N q ε F p P φ ξ ρ d.W G V₀ v₀)
    (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (ref : General.Reference N n β φ ε B L d τ G T V₀)
    (ok : ExteriorReady β ρ L H ε) (fees : ∀ i, NearReady i (a₀.data i) ρ d.W ε)
    (hH : 0 ≤ H) (bounds : AwayBounds ε H x G V₀)
    (press : S ⊆ Ω) (hl : ε^50 < l) (hN : 21 ≤ N)
    (ht : 0 < t) (low : Joined.Minimum w.time t) (top : t ≤ l+ε^50) (hd : 0 < δ) :
    ∃ h > (0:ℝ), ∀ z ∈ under (firstRoof w.time w.place t δ h), ReachedAt 5 w.u β ρ v₀ z := by
  have core := w.windows plane ok fees press low hd
  have hq : 1 ≤ mixedExponent N q := by unfold mixedExponent; omega
  obtain ⟨h,hh,patch⟩ := patch_union ref.amplitude.1 top core
    (fun z late early far => exterior_patch ok w.arr ref hH hN hq bounds press w.base.wide
      w.base.pos hl (fun y => (plane.envelope.graph.bounds y).1) late early far)
  exact ⟨h,hh,w.base.include_order (by decide) (by decide)
    (w.surfaces.first_top (Ioo_subset_Ioc_self ref.amplitude) ht hh δ) patch⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Witness.windows
#print axioms MHDFourCusp.MHD.General.Comparison.Witness.extra
