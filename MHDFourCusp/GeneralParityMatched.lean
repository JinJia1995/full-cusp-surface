import MHDFourCusp.GeneralParityDistance

/-!
# First contacts are exchanged in fast or slow pairs, including reflected positions
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.EqualRates
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open Divergence (Point)
open Parity (Partner Paired)
open Comparison (CompleteSlice RoofResult)
open MHDFourCusp.Cauchy (SurfaceData Height)
variable {b : ↥fields} {g : Cauchy.Datum} {d : PlaneBounds} {τ a x : Family → ℝ}
    {ε ρ l t : ℝ} {G H₀ : ℝ → ℝ} {U : PlaneRays.Profile} {T Y : SurfaceData}
    {u : Development (Cauchy.problem (Metric.ball (background b) ρ) g)}
    {R : Height} {A : Set Point} {i j : Family} {y : Angles}
open scoped ContDiff

def attains (T : SurfaceData) (t : ℝ) (i : Family) : Prop := ∃ y, t = T i y

/-- The positions are reflected on the minimizing sets. No equality of
the two time graphs away from the first slice is needed. -/
structure Matched (u : Development (Cauchy.problem (Metric.ball (background b) ρ) g))
    (T Y : SurfaceData) (t : ℝ) : Prop extends Paired u T Y t where
  mirrored : ∀ i y, t = T i y → t = T (exchange i) (-y) ∧ Y (exchange i) (-y) = -Y i y
  fast : attains T t .leftFast ↔ attains T t .rightFast
  slow : attains T t .leftSlow ↔ attains T t .rightSlow
  alternatives : (attains T t .leftFast ∧ attains T t .rightFast) ∨
    (attains T t .leftSlow ∧ attains T t .rightSlow)

theorem matched (he : ε ∈ Ioo 0 (threshold d)) (sym : Parity.SymmetricDatum g)
    (plane : PlaneResult b (pulse even b) ε ρ d (prediction even b) τ a x l G H₀ U)
    (roof : RoofResult u b ε ρ d (prediction even b) τ x T Y R)
    (sl : CompleteSlice u T Y t A) (ht : l-ε^50/2 ≤ t) : Matched u T Y t := by
  have h := Parity.paired b.property he.1 sym plane.neighborhood roof sl
  have large := first_large he plane ht
  have each (i : Family) (y : Angles) (eq : t = T i y) :
      t = T (exchange i) (-y) ∧ Y (exchange i) (-y) = -Y i y := by
    obtain ⟨j,hj⟩ := (h.every i y eq).exists
    rw [← identify roof sl.positive large eq hj]
    exact hj.2.2
  have flip (i) : attains T t i → attains T t (exchange i) := by
    rintro ⟨z,hz⟩
    exact ⟨-z,(each i z hz).1⟩
  refine ⟨h,each,⟨flip .leftFast,flip .rightFast⟩,⟨flip .leftSlow,flip .rightSlow⟩,?_⟩
  obtain ⟨i,y,eq⟩ := sl.minimum.2
  have hi : attains T t i := ⟨y,eq⟩
  cases i with
  | leftFast => exact Or.inl ⟨hi,flip _ hi⟩
  | rightFast => exact Or.inl ⟨flip _ hi,hi⟩
  | leftSlow => exact Or.inr ⟨hi,flip _ hi⟩
  | rightSlow => exact Or.inr ⟨flip _ hi,hi⟩

end MHDFourCusp.MHD.General.EqualRates
end
#print axioms MHDFourCusp.MHD.General.EqualRates.matched
