import MHDFourCusp.GeneralFormationGeometry

/-!
# Reading the physical conclusion from the common limiting witness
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


theorem Witness.roof_result
    (w : Witness a₀ τ x m₀ N q ε F p P φ ξ ρ d.W G V₀ v₀)
    (cl : Classical (N-4) (mixedExponent N q) ε β φ ξ ρ G V₀ v₀)
    (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (he : ε ∈ Ioc 0 1) (small : 2*ε^16 < d.W) (speed : ∀ i, |(d₀ i).c| ≤ 2) :
    RoofResult v₀ β ε ρ d d₀ τ x w.time w.place (RoofAt a₀ G τ ε w.time w.place) := by
  have chart := w.surfaces.chart
  have located := fun i => (chart i).located
  have smooth : ContDiff ℝ 10 G :=
    plane.envelope.graph.smooth.of_le (WithTop.coe_le_coe.mpr le_top)
  refine ⟨cl.greatest,cl.union,cl.physical,w.surfaces.top,
    commonRoof.smooth smooth (fun i => (located i).smooth) (fun i => (located i).position),
    fun z hz => (w.surfaces.inside z hz).1,w.surfaces.edge,w.surfaces.missing,w.surfaces.center,?_,
    fun i => (chart i).site.periodic,fun i => (located i).periodic,?_,
    separate_angles plane.gap small located,?_,located,?_⟩
  · intro z hz
    have live : Reached w.u β ρ v₀ z :=
      hz.elim (w.surfaces.inside z) (w.surfaces.regular z)
    exact ⟨live.1,live.2.1,fun ht => (live.2.2.2 ht).2.2.1⟩
  · intro i z
    exact (w.surfaces.top.positive (w.place i z) z).trans_eq (w.surfaces.center i z)
  · intro i
    unfold Compression
    rw [← a₀.row i ε]
    exact (chart i).vertical
  intro i
  exact (located i).expansion he (speed i) (plane.expansion i).1 (plane.expansion i).2.1

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Witness.roof_result
