import MHDFourCusp.TiltedContactFace

/-!
# Separate roof lifts without an order on the contact times
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHDFourCusp.Cauchy (contacts SurfaceData Height under face top event_mem_iff Admissible)
open MHDFourCusp.Cauchy.CuspRoof (times roof vanish away peak peak_zero peak_strict)
open scoped ContDiff

variable {B : ℝ → ℝ} {h : ℝ} {w τ : Family → ℝ} {S X : SurfaceData}
  {P : FullBoundary.Problem 2 MHD.State} {u : Development P}
  {A : Set (Cartesian.Space 2)}

/-- Spatial separation suffices, even when distinct families have
identical plane times. -/
def DisjointBands (w : Family → ℝ) (X : SurfaceData) : Prop :=
  ∀ i j x y, |x-X i y| < w i → |x-X j y| < w j → i = j

theorem in_band {i : Family} {x : ℝ} {y : Y 2}
    (wide : ∀ j, 0 < w j) (loc : |x-X i y| < w i)
    (flat : ∀ j, |x-X j y| < w j → B x = τ j) (sep : DisjointBands w X) :
    MHDFourCusp.Cauchy.CuspRoof.roof B h w S X x y = τ i-2*h + (h+S i y)*peak ((x-X i y)/w i) := by
  rw [MHDFourCusp.Cauchy.CuspRoof.roof,flat i loc,Finset.sum_eq_single i]
  · rfl
  · intro j _ neq
    apply vanish (wide j)
    exact le_of_not_gt fun h' => neq (sep j i x y h' loc)
  · simp

theorem band_center (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → B x = τ i)
    (sep : DisjointBands w X) (i : Family) (y : Y 2) :
    MHDFourCusp.Cauchy.CuspRoof.roof B h w S X (X i y) y = times τ h S i y := by
  have near : |X i y-X i y| < w i := by simpa using wide i
  rw [in_band wide near (fun j => flat j _ y) sep,sub_self,_root_.zero_div,peak_zero,times]
  ring

/-- Within a single lift there is strict clearance away from the
center. The older open development suffices outside all four lifts. -/
theorem band_column (hh : 0 < h) (pos : ∀ i y, 0 < S i y) (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → B x = τ i) (sep : DisjointBands w X)
    (old : ∀ x y t, 0 ≤ t → t < B x-h/2 → event t x y ∈ A)
    (new : ∀ i x y, |x-X i y| < w i → ∀ t ∈ Ico 0 (times τ h S i y), event t x y ∈ A)
    (x : ℝ) (y : Y 2) {t : ℝ} (ht : 0 ≤ t) (below : t ≤ MHDFourCusp.Cauchy.CuspRoof.roof B h w S X x y)
    (off : t = MHDFourCusp.Cauchy.CuspRoof.roof B h w S X x y → event t x y ∉ contacts (times τ h S) X) :
    event t x y ∈ A := by
  by_cases near : ∃ i, |x-X i y| < w i
  · obtain ⟨i,hi⟩ := near
    apply new i x y hi t
    refine ⟨ht,?_⟩
    by_cases eq : x = X i y
    · subst x
      rcases lt_or_eq_of_le below with lt|touch
      · exact lt.trans_eq (band_center wide flat sep i y)
      exact False.elim (off touch (event_mem_iff.mpr
        ⟨i,touch.trans (band_center wide flat sep i y),rfl⟩))
    have small := mul_lt_mul_of_pos_left
      (peak_strict (div_ne_zero (sub_ne_zero.mpr eq) (wide i).ne')) (add_pos hh (pos i y))
    rw [in_band wide hi (fun j => flat j x y) sep] at below
    unfold times
    linarith only [small,below]
  · have far (i) : w i ≤ |x-X i y| := le_of_not_gt fun hi => near ⟨i,hi⟩
    rw [away wide far] at below
    exact old x y t ht (by linarith only [below,hh])

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.in_band
#print axioms MHDFourCusp.MHD.General.Comparison.band_center
#print axioms MHDFourCusp.MHD.General.Comparison.band_column
