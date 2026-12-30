import MHDFourCusp.GeneralCapSurface
import MHDFourCusp.GeneralSideFamily

/-!
# The four limiting charts and their shared spacelike roof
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

def RoofAt (a : FamilyBounds β) (G : ℝ → ℝ) (τ : Family → ℝ) (ε : ℝ)
    (T X : SurfaceData) : Height :=
  commonRoof G τ ε (fun i => bandWidth i (a.data i) ε) T X

structure FourSurfaces (u : ∀ i, Development (Cauchy.problem S (g₁ i)))
    (v : Development (Cauchy.problem S g₀)) (a : FamilyBounds β) (ε ρ W₁ : ℝ)
    (G : ℝ → ℝ) (τ x : Family → ℝ) (A₁ : ℕ → Family → Angles → ℝ)
    (Z₁ : ℕ → Family → Angles → Point) (T X : SurfaceData) : Prop where
  chart : ∀ i, SurfaceAt u β ε ρ W₁ v i (a.data i) (a.branch i) (τ i) (x i)
    (fun j => A₁ j i) (fun j => Z₁ j i) (T i) (X i)
  top : Admissible (RoofAt a G τ ε T X)
  inside : ∀ z ∈ under (RoofAt a G τ ε T X), Reached u β ρ v z
  edge : face (RoofAt a G τ ε T X) ∩ frontier v.dom = contacts T X
  missing : face (RoofAt a G τ ε T X) \ v.dom = contacts T X
  center : ∀ i z, RoofAt a G τ ε T X (X i z) z = T i z
  regular : ∀ z ∈ face (RoofAt a G τ ε T X) \ contacts T X, Reached u β ρ v z

theorem CapBase.four (a : CapBase u β ε ρ G v) (press : S ⊆ Ω)
    {α : Family → ℝ} (plane : PlaneResult β φ ε ρ d d₀ τ α x l R G U)
    (floor : 2*ε^50 < l) (hp : 0 < ε)
    (ready : ∀ i, SurfaceReady i (a₀.data i) ρ d.W ε)
    (p : ∀ j, FourPencils (u j) a₀ ε τ x m₀) :
    FourSurfaces u v a₀ ε ρ d.W G τ x (fun j => (p j).T) (fun j => (p j).Y)
      (fun i => value (readings (τ i) ε (fun j => (p j).T i)))
      (fun i => value (longitudes (fun j => (p j).Y i))) := by
  have hl : ε^50 < l := by linarith only [floor,pow_pos hp 50]
  have adm := lowered_admissible plane.envelope hl
  have charts (i) := (ready i).surface a press (fun j => (p j).get i)
    plane.envelope.graph.slope adm (plane.envelope.graph.plateau i)
  let T := fun i => value (readings (τ i) ε (fun j => (p j).T i))
  let X := fun i => value (longitudes (fun j => (p j).Y i))
  have low := a.include_under adm (fun _ hz late => (not_lt.mpr late hz.2).elim)
  let A := {z | Reached u β ρ v z}
  have old (y z t) (ht : 0 ≤ t) (lt : t < G y-ε^50/2) : FullAtlas.event t y z ∈ A := by
    apply low
    change 0 ≤ Cartesian.time 2 (FullAtlas.event t y z) ∧
      Cartesian.time 2 (FullAtlas.event t y z) <
        G (Cartesian.longitudinal 2 (FullAtlas.event t y z))-ε^50/2
    simpa only [FullAtlas.time_event,FullAtlas.long_event] using And.intro ht lt
  have all := commonRoof.control (u := v) (A := A) (T := T) (X := X)
    hp (fun y => floor.trans_le (plane.envelope.graph.bounds y).1)
    plane.envelope.graph.slope plane.gap plane.envelope.graph.plateau
    (fun i => (charts i).site) old
    (fun i y z hy t ht => ((charts i).columns.cover z y hy.le t ht).reached)
    (fun _ hz => hz.1) (fun i z => ((charts i).vertical z).2.1)
  obtain ⟨top,inside,edge,miss,center,reg⟩ := all
  exact ⟨charts,top,fun _ hz => inside hz,edge,miss,center,fun _ hz => reg hz⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CapBase.four
