import MHDFourCusp.GeneralParitySign
import MHDFourCusp.GeneralPhysicalFirstPoint

/-!
# A partner of opposite propagation sign at every first contact
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Parity
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullAtlas (event)
open FullCover (Angles)
open Divergence (Point Field dt dx spatial)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1100
open Cartesian (time e)
open FullAtlas (time_event)
open MHDFourCusp.Cauchy (under shift Regular Admissible Neighborhood)
variable {b r t : ℝ} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem (Metric.ball (background b) r) g)}
open PressureRows (D db)
open CartesianEnergy.FiniteLimit (exclusion_of_pole)
variable {y : Angles} {X s ε : ℝ} {i j : Family}
open Comparison (CompleteSlice RoofResult)
open Cauchy (SurfaceData Height)
variable {d : PlaneBounds} {d₀ : Family → Localization.Profile} {τ x : Family → ℝ}
    {T Y : SurfaceData} {R : Height} {A : Set Point}

/-- This condition is on the actual minimizing graph times. -/
def Partner (T Y : SurfaceData) (t : ℝ) (i : Family) (y : Angles) (j : Family) : Prop :=
  j ≠ i ∧ j.sign = -i.sign ∧ t = T j (-y) ∧ Y j (-y) = -Y i y

theorem partner (hb : b ∈ fields) (he : 0 < ε) (sym : SymmetricDatum g)
    (hood : Neighborhood (Metric.ball (background b) r))
    (roof : RoofResult u b ε r d d₀ τ x T Y R) (sl : CompleteSlice u T Y t A)
    (eq : t = T i y) : ∃! j, Partner T Y t i y j := by
  have sub : under (fun _ _ => t) ⊆ u.dom := fun z hz => sl.slab.1.2 z hz.1 hz.2
  have same := reflected_eq sym hood sl.positive sub roof.physical roof.greatest
  have pole := (roof.pole i y).2.2.1
  rw [← eq] at pole
  obtain ⟨miss,hi⟩ := opposite_pole same sub roof.physical sl.positive pole
  obtain ⟨j,ht,hx,_,only⟩ := sl.missing_family roof miss
  have hj := (roof.pole j (-y)).2.2.1
  rw [← ht,← hx] at hj
  have op := opposite_sign hb he hi hj
  have ne : j ≠ i := by
    rintro rfl
    rcases j.sign_cases with h|h <;> norm_num [h] at op
  exact ⟨j,⟨ne,op,ht,hx.symm⟩,fun k h => only k h.2.2.1 h.2.2.2.symm⟩

structure Paired (u : Development (Cauchy.problem (Metric.ball (background b) r) g))
    (T Y : SurfaceData) (t : ℝ) : Prop where
  every : ∀ i y, t = T i y → ∃! j, Partner T Y t i y j
  both : ∃ i j y, t = T i y ∧ i ≠ j ∧ j.sign = -i.sign ∧ t = T j (-y) ∧ Y j (-y) = -Y i y
  missing : ∀ a y, event t a y ∉ u.dom ↔ event t (-a) (-y) ∉ u.dom

theorem paired (hb : b ∈ fields) (he : 0 < ε) (sym : SymmetricDatum g)
    (hood : Neighborhood (Metric.ball (background b) r))
    (roof : RoofResult u b ε r d d₀ τ x T Y R) (sl : CompleteSlice u T Y t A) :
    Paired u T Y t := by
  have all (i y) (h : t = T i y) := partner hb he sym hood roof sl h
  have reflect (a y) (h : event t a y ∉ u.dom) : event t (-a) (-y) ∉ u.dom := by
    obtain ⟨i,hi,rfl⟩ := (sl.missing a y).1.mp h
    obtain ⟨j,_,_,ht,hx⟩ := (all i y hi).exists
    exact (sl.missing _ _).1.mpr ⟨j,ht,hx.symm⟩
  obtain ⟨i,y,hi⟩ := sl.minimum.2
  obtain ⟨j,ne,op,ht,hx⟩ := (all i y hi).exists
  refine ⟨all,⟨i,j,y,hi,ne.symm,op,ht,hx⟩,fun a z => ⟨reflect a z,fun h => ?_⟩⟩
  simpa only [neg_neg] using reflect (-a) (-z) h

end MHDFourCusp.MHD.General.Parity
end
#print axioms MHDFourCusp.MHD.General.Parity.partner
#print axioms MHDFourCusp.MHD.General.Parity.paired
