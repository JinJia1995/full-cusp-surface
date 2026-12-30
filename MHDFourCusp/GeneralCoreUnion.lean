import MHDFourCusp.GeneralCoreWindow
import MHDFourCusp.GeneralAwayWindow
import MHDFourCusp.GeneralRoofSlice
import MHDFourCusp.GeneralCapWitness

/-!
# The intersection of the four upper windows with the exterior time interval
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

theorem patch_union (he : 0 < ε) (low : t ≤ l+ε^50)
    (core : ∀ i, CoreWindow u β ρ ε (x i) t δ G (T₂ i) (X₂ i))
    (outside : ∀ z : Point, lowered G (ε^50/2) (axis z) ≤ clock z →
      clock z < l+2*ε^50 → Far ε x (axis z) → DiskPatch 5 u β (ρ/2) z) :
    ∃ h > (0:ℝ), ∀ z ∈ under (firstRoof T₂ X₂ t δ h),
      lowered G (ε^50/2) (axis z) ≤ clock z → DiskPatch 5 u β (ρ/2) z := by
  choose h pos work using core
  obtain ⟨i,_,least⟩ := Finset.exists_min_image Finset.univ h
    ⟨Family.leftFast,Finset.mem_univ _⟩
  let a := min (h i) (ε^50)
  refine ⟨a,lt_min (pos i) (pow_pos he 50),?_⟩
  intro z hz late
  have live : clock z < firstRoof T₂ X₂ t δ a (axis z) (FullAtlas.transverse z) := hz.2
  have up : clock z < t+a :=
    (live.trans_le (firstRoof.le _ _ _ _ _ _ _ i)).trans_le
      (add_le_add_left (min_le_left _ _) _)
  by_cases far : Far ε x (axis z)
  · exact outside z late (by linarith only [up,low,show a ≤ ε^50 from min_le_right _ _]) far
  unfold Far at far
  push_neg at far
  obtain ⟨j,close⟩ := far
  have bound : a ≤ h j := (min_le_left _ _).trans (least j (Finset.mem_univ j))
  exact work j z close late (up.trans_le (add_le_add_left bound _))
    (fun ht => (firstRoof.away ht live j).1.le)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.patch_union
