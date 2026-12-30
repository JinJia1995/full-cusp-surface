import MHDFourCusp.FirstLimitRoof
import MHDFourCusp.Timing

/-!
# A first time and a common auxiliary graph for tied contact times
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

theorem contact_minimum (per : ∀ i, TorusPeriodic (T i)) (reg : ∀ i, Continuous (T i)) :
    ∃ t, Joined.Minimum T t := by
  choose a b bound using fun i => (per i).extremal (reg i)
  obtain ⟨i,_,lo⟩ := Finset.exists_min_image Finset.univ (fun i => T i (a i))
    ⟨Family.leftFast,Finset.mem_univ _⟩
  exact ⟨_,fun j z => (lo j (Finset.mem_univ j)).trans (bound j z).1,i,a i,rfl⟩

def firstRoof (T X : SurfaceData) (t δ h : ℝ) : Height :=
  fun x y => Finset.univ.inf' ⟨Family.leftFast,Finset.mem_univ _⟩
    (fun i => ledge (T i) (X i) t δ h x y)

theorem firstRoof.le (T X : SurfaceData) (t δ h x : ℝ) (y : Angles) (i : Family) :
    firstRoof T X t δ h x y ≤ ledge (T i) (X i) t δ h x y :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem firstRoof.lower (T X : SurfaceData) (t δ : ℝ) (hh : 0 < h) (x : ℝ) (y : Angles) :
    t ≤ firstRoof T X t δ h x y :=
  by
    unfold firstRoof
    apply Finset.le_inf'
    intro i _
    exact le_add_of_nonneg_right (le_min hh.le (le_max_left _ _))

theorem firstRoof.member (T X : SurfaceData) (t δ h x : ℝ) (y : Angles) :
    ∃ i, firstRoof T X t δ h x y = ledge (T i) (X i) t δ h x y := by
  obtain ⟨i,_,eq⟩ := Finset.exists_mem_eq_inf'
    ⟨Family.leftFast,Finset.mem_univ _⟩ (fun i => ledge (T i) (X i) t δ h x y)
  exact ⟨i,eq⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.contact_minimum
#print axioms MHDFourCusp.MHD.General.Comparison.firstRoof.le
#print axioms MHDFourCusp.MHD.General.Comparison.firstRoof.lower
#print axioms MHDFourCusp.MHD.General.Comparison.firstRoof.member
