import MHDFourCusp.GeneralCoreUnion

/-!
# Attainment, positivity and the admissible joint roofs at the minimum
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

theorem FourSurfaces.minimum
    (h : FourSurfaces u v a₀ ε ρ W₁ G τ x A₁ Z₁ T₂ X₂)
    (base : ∃ i, l = τ i) :
    ∃ t > (0:ℝ), Joined.Minimum T₂ t ∧ t ≤ l+ε^50 := by
  obtain ⟨t,low⟩ := contact_minimum (fun i => (h.chart i).site.periodic)
    (fun i => (h.chart i).site.time.continuous)
  obtain ⟨i,y,eq⟩ := low.2
  have pos : 0 < T₂ i y := (h.top.positive (X₂ i y) y).trans_eq (h.center i y)
  refine ⟨t,by linarith only [eq,pos],low,?_⟩
  obtain ⟨j,hj⟩ := base
  linarith only [hj,low.1 j y,((h.chart j).site.bounds y).2]

theorem FourSurfaces.first_top
    (h : FourSurfaces u v a₀ ε ρ W₁ G τ x A₁ Z₁ T₂ X₂)
    (he : ε ∈ Ioc (0:ℝ) 1) (ht : 0 < t) {a : ℝ} (ha : 0 < a) (δ : ℝ) :
    Admissible (firstRoof T₂ X₂ t δ a) := by
  apply firstRoof.admissible
  intro i
  have s := (h.chart i).site
  refine Cauchy.FirstLimit.admissible s.periodic s.turn (h.chart i).columns.slope ?_ ht δ ha
  have cost (y) : ‖fderiv ℝ (X₂ i) y‖ ≤ 1 := by
    have b := (s.small y).2
    rw [show 1 = 0+1 by rfl,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero,
      fderiv_sub_const] at b
    exact b.trans (pow_le_one₀ he.1.le he.2)
  intro y z
  simpa only [one_mul] using Cauchy.CuspRoof.price_of_deriv s.place cost y z

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.FourSurfaces.minimum
#print axioms MHDFourCusp.MHD.General.Comparison.FourSurfaces.first_top
