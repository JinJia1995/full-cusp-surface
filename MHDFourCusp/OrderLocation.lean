import MHDFourCusp.OrderError
import MHDFourCusp.GeneralCapExpansion

/-!
# The location formula for points on the actual four surfaces
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Cusp.FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
open Comparison (Expansion)
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {l : Layout I a}
    {s : Schedule} {ε δ C : ℝ} {T X : SurfaceData} {i j : Family}

/-- Error coefficients independent of the angle, the order, the leading
times in the closed box and the perturbation in the Sobolev ball. -/
structure Location (C ε : ℝ) (a α σ : Family → ℝ) (T X : SurfaceData) : Prop where
  time : ∀ i y, |T i y - (α i/ε+σ i)| ≤ C*ε
  position : ∀ i y, |X i y - (i.c*α i/ε+(i.c*σ i+a i))| ≤ 3*C*ε

theorem Location.gap (h : Location C ε a α σ T X) (i j : Family) (y z : Angles) :
    |(T j z-T i y) - ((α j-α i)/ε+σ j-σ i)| ≤ 2*C*ε :=
  gap_error (h.time i y) (h.time j z)

theorem location_of_expansion
    (h : ∀ i, Expansion (l.predict s i) ε C (T i) (X i)) :
    Location (2*C+3) ε a (targets s) (l.shift s) T X := by
  have err (i : Family) (y : Angles) :
      |T i y - (targets s i/ε+l.shift s i)| ≤ (2*C+3)*ε ∧
      |X i y - (i.c*T i y+a i)| ≤ (2*C+3)*ε := by
    have e := (h i).1 y 0 (by decide)
    obtain ⟨_,ht,hc,hx⟩ := l.leading s i
    rw [norm_iteratedFDeriv_zero,norm_iteratedFDeriv_zero,Real.norm_eq_abs,Real.norm_eq_abs] at e
    simp only [ht,hc,hx] at e
    exact e
  exact ⟨fun i y => (err i y).1,fun i y =>
    place_error i (a i) (err i y).1 (err i y).2⟩

theorem Layout.Resolved.time_gap (hr : l.Resolved s C δ ε)
    (h : Location C ε a (targets s) (l.shift s) T X)
    (hij : δ ≤ targets s j-targets s i) (y z : Angles) :
    (targets s j-targets s i)/(2*ε) < T j z - T i y := by
  have r := gap_bound hr.small.1 (h.time i y) (h.time j z) (hr.times i j)
  refine lt_of_le_of_lt ?_ r
  rw [div_mul_eq_div_div,div_le_div_iff_of_pos_right hr.small.1]
  linarith only [hij]

theorem Layout.Resolved.space_gap (hr : l.Resolved s C δ ε)
    (h : Location C ε a (targets s) (l.shift s) T X)
    (hij : i.index < j.index) (y z : Angles) :
    4/(5*ε) < X j z - X i y := by
  have r := gap_bound hr.small.1 (h.position i y) (h.position j z) (hr.sites i j)
  refine lt_trans ?_ r
  rw [div_mul_eq_div_div,div_lt_div_iff_of_pos_right hr.small.1]
  linarith only [separated hij (targets_band s i) (targets_band s j)]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Location.gap
#print axioms MHDFourCusp.MHD.General.Prescribed.location_of_expansion
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.time_gap
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.space_gap
