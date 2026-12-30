import MHDFourCusp.OrderMain

/-!
# Which family is missing from the first full slice?
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Comparison
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 1150
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {s : Schedule}
    {l : Layout I a} {A C ε ρ t : ℝ} {d : PlaneBounds}
    {r : Rank} {T X : SurfaceData} {m N P : ℕ}

/-- Names of the first family and of all missing points at the first time. -/
theorem SurfaceOrder.first_slice {P₀ : FullBoundary.Problem 2 State}
    {u : Development P₀} {D : Set PressureEnergy.Point}
    (h : SurfaceOrder C ε (delta r α) a α σ T X t)
    (ho : Strict r α) (sl : CompleteSlice u T X t D) :
    (∃ y, t = T (r.symm 0) y) ∧ (∀ i y, t = T i y → r i = 0) ∧
    ∀ w y, event t w y ∉ u.dom ↔ t = T (r.symm 0) y ∧ w = X (r.symm 0) y := by
  have only (i y) (eq : t = T i y) : i = r.symm 0 :=
    r.eq_symm_apply.mpr (h.ranked_first ho eq)
  obtain ⟨i,y,hy⟩ := sl.minimum.2
  refine ⟨⟨y,(only i y hy) ▸ hy⟩,fun _ _ eq => h.ranked_first ho eq,?_⟩
  intro w z
  rw [(sl.missing w z).1]
  constructor
  · rintro ⟨j,ht,hx⟩
    rw [← only j z ht]
    exact ⟨ht,hx⟩
  · exact fun e => ⟨r.symm 0,e⟩

theorem pressure_positive {W : Set State} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem W g)}
    (hood : Cauchy.Neighborhood W) (z : PressureEnergy.Point) (hz : z ∈ u.dom) :
    0 < u.sol z p := (hood.safe (u.safe hz)).1

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.first_slice
#print axioms MHDFourCusp.MHD.General.Prescribed.pressure_positive
