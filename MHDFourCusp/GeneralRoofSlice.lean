import MHDFourCusp.GeneralRoofFirst

/-!
# Exact first slab and all minimizing families
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHDFourCusp.Cauchy (contacts SurfaceData Height under face top event_mem_iff Admissible
  TorusPeriodic Joined)
open MHDFourCusp.Cauchy.FirstLimit (ledge gap)
open FullCover (Angles)
open scoped ContDiff

variable {T X : SurfaceData} {t h δ x : ℝ} {y : Angles}

variable {P : Problem 2 State} {v : Development P} {A : Set (Cartesian.Space 2)}

structure CompleteSlice (v : Development P) (T X : SurfaceData) (t : ℝ)
    (A : Set (Cartesian.Space 2)) : Prop where
  positive : 0 < t
  minimum : Joined.Minimum T t
  slab : IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ Cartesian.time 2 p →
    Cartesian.time 2 p < b → p ∈ v.dom} t
  missing : ∀ x y, (event t x y ∉ v.dom ↔ ∃ i, t = T i y ∧ x = X i y) ∧
    (event t x y ∉ v.dom → event t x y ∈ frontier v.dom)
  regular : ∀ p, 0 ≤ Cartesian.time 2 p → Cartesian.time 2 p ≤ t → p ∉ contacts T X → p ∈ A

theorem complete_slice (ht : 0 < t) (low : Joined.Minimum T t) (sub : A ⊆ v.dom)
    (edge : ∀ i y, event (T i y) (X i y) y ∈ frontier v.dom ∧ event (T i y) (X i y) y ∉ v.dom)
    (extra : ∀ δ > (0:ℝ), ∃ h > (0:ℝ), under (firstRoof T X t δ h) ⊆ A) :
    CompleteSlice v T X t A := by
  have regular (p) (hp : 0 ≤ Cartesian.time 2 p) (late : Cartesian.time 2 p ≤ t)
      (miss : p ∉ contacts T X) : p ∈ A := by
    obtain ⟨δ,hδ,room⟩ := firstRoof.room (X := X) (x := Cartesian.longitudinal 2 p)
      (y := FullAtlas.transverse p) low late (by rwa [event_coordinates])
    obtain ⟨h,hh,inside⟩ := extra δ hδ
    exact inside ⟨hp,room h hh⟩
  refine ⟨ht,low,⟨⟨ht.le,?_⟩,?_⟩,?_,regular⟩
  · intro p hp lt
    apply sub
    apply regular p hp lt.le
    rintro ⟨i,y,rfl⟩
    rw [time_event] at lt
    exact not_lt_of_ge (low.1 i y) lt
  · intro b hb
    obtain ⟨i,y,eq⟩ := low.2
    apply le_of_not_gt
    intro bad
    exact (edge i y).2 (hb.2 _ (by rw [time_event,← eq]; exact ht.le)
      (by rw [time_event,← eq]; exact bad))
  intro x y
  have hit : event t x y ∉ v.dom ↔ ∃ i, t = T i y ∧ x = X i y := by
    constructor
    · intro no
      apply _root_.Classical.byContradiction
      intro miss
      exact no (sub (regular _ (by rw [time_event]; exact ht.le) (time_event _ _ _).le
        (fun inp => miss (event_mem_iff.mp inp))))
    rintro ⟨i,eq,loc⟩
    rw [eq,loc]
    exact (edge i y).2
  refine ⟨hit,?_⟩
  intro no
  obtain ⟨i,eq,loc⟩ := hit.mp no
  rw [eq,loc]
  exact (edge i y).1

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.complete_slice
