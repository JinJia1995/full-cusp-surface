import MHDFourCusp.OrderSites

/-!
# Four fixed intervals for every permutation
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

/-- In the spatial order 1,3,5,7 the centers are -3/4, -1/4, 1/4, 3/4. -/
def centers (i : Family) : ℝ := ((i.index : ℝ) - 4)/4

def intervals (i : Family) : Set ℝ := Ioo (centers i-1/8) (centers i+1/8)

theorem intervals_open (i : Family) : IsOpen (intervals i) := isOpen_Ioo

theorem intervals_inside (i : Family) : closure (intervals i) ⊆ Ioo (-1) 1 := by
  apply (closure_minimal Ioo_subset_Icc_self isClosed_Icc).trans
  have h : -3/4 ≤ centers i ∧ centers i ≤ 3/4 := by
    cases i <;> norm_num [centers,Family.index]
  intro x hx
  rcases hx with ⟨lo,hi⟩
  constructor <;> linarith only [lo,hi,h.1,h.2]

theorem centers_apart {i j : Family} (h : i ≠ j) : 1/2 ≤ |centers i - centers j| := by
  cases i <;> cases j <;> norm_num [centers,Family.index] at * <;>
    rw [abs_of_nonneg (by positivity)] <;> norm_num

theorem intervals_disjoint (i j : Family) (h : i ≠ j) :
    Disjoint (intervals i) (intervals j) := by
  rw [disjoint_left]
  rintro x ⟨hi,hi'⟩ ⟨hj,hj'⟩
  have lt : |centers i - centers j| < 1/2 := by
    apply abs_lt.mpr
    constructor <;> linarith
  exact (not_le.mpr lt) (centers_apart h)

def exampleLayout : Layout intervals centers where
  radius := fun _ => 1/16
  pos := fun _ => by norm_num
  inside := by
    intro i x h
    rw [abs_le] at h
    constructor <;> linarith
  bounded := fun i => subset_closure.trans (intervals_inside i)
  disjoint := intervals_disjoint

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.intervals_open
#print axioms MHDFourCusp.MHD.General.Prescribed.intervals_inside
#print axioms MHDFourCusp.MHD.General.Prescribed.centers_apart
#print axioms MHDFourCusp.MHD.General.Prescribed.intervals_disjoint
