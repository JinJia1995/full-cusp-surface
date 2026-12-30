import MHDFourCusp.GeneralRoofMinimum

/-!
# Auxiliary roofs for reaching all regular points on the first slice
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

theorem firstRoof.admissible (ad : ∀ i, Admissible (ledge (T i) (X i) t δ h)) :
    Admissible (firstRoof T X t δ h) := by
  have hit (p : Space 2) : ∃ i, top (firstRoof T X t δ h) p =
      top (ledge (T i) (X i) t δ h) p := firstRoof.member _ _ _ _ _ _ _
  have up (p : Space 2) (i : Family) :
      top (firstRoof T X t δ h) p ≤ top (ledge (T i) (X i) t δ h) p :=
    firstRoof.le _ _ _ _ _ _ _ i
  refine ⟨?_,?_,?_⟩
  · intro x y
    obtain ⟨i,eq⟩ := firstRoof.member T X t δ h x y
    exact ((ad i).positive _ _).trans_eq eq.symm
  · intro j p
    apply le_antisymm
    · obtain ⟨i,eq⟩ := hit p
      exact (up _ i).trans_eq (((ad i).periodic j p).trans eq.symm)
    obtain ⟨i,eq⟩ := hit (Cauchy.shift j p)
    exact (up p i).trans_eq (((ad i).periodic j p).symm.trans eq.symm)
  intro p q
  obtain ⟨i,eq⟩ := hit q
  rw [eq]
  exact (sub_le_sub (up p i) le_rfl).trans ((ad i).slope p q)

theorem firstRoof.away {s : ℝ} (hs : t ≤ s) (live : s < firstRoof T X t δ h x y)
    (i : Family) : δ < gap (T i) (X i) t x y ∧ s < t+h :=
  MHDFourCusp.Cauchy.FirstLimit.away hs (live.trans_le (firstRoof.le _ _ _ _ _ _ _ i))

theorem firstRoof.room (low : Joined.Minimum T t) {s : ℝ} (hs : s ≤ t)
    (miss : event s x y ∉ contacts T X) :
    ∃ δ > (0:ℝ), ∀ h > (0:ℝ), s < firstRoof T X t δ h x y := by
  rcases hs.eq_or_lt with eq|lt
  · subst s
    have positive (i : Family) : 0 < gap (T i) (X i) t x y := by
      unfold gap
      rcases (low.1 i y).eq_or_lt with e|less
      · have ne : x ≠ X i y := fun ex => miss (event_mem_iff.mpr ⟨i,e,ex⟩)
        rw [e,sub_self,zero_add]
        exact abs_pos.mpr (sub_ne_zero.mpr ne)
      exact add_pos_of_pos_of_nonneg (sub_pos.mpr less) (abs_nonneg _)
    obtain ⟨i,_,min⟩ := Finset.exists_min_image Finset.univ (fun i => gap (T i) (X i) t x y)
      ⟨Family.leftFast,Finset.mem_univ _⟩
    refine ⟨_,half_pos (positive i),?_⟩
    intro h hh
    obtain ⟨j,eq⟩ := firstRoof.member T X t (gap (T i) (X i) t x y/2) h x y
    rw [eq]
    exact MHDFourCusp.Cauchy.FirstLimit.longer hh
      ((half_lt_self (positive i)).trans_le (min j (Finset.mem_univ j)))
  exact ⟨1,zero_lt_one,fun _ hh => lt.trans_le (firstRoof.lower _ _ _ _ hh _ _)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.firstRoof.admissible
#print axioms MHDFourCusp.MHD.General.Comparison.firstRoof.away
#print axioms MHDFourCusp.MHD.General.Comparison.firstRoof.room
