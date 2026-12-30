import MHDFourCusp.CollarRoofCompare

/-! A band already known to lie in the greatest development gives
a taller old roof for the next Cauchy splice. Outside the band,
the original roof is not raised. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.CollarRoof
open Cusp Cusp.Cartesian Cusp.FullBoundary Set

theorem known_band_raises_roof {P : FullBoundary.Problem 2 MHD.State}
    (u : Development P) {R : ℝ → ℝ} {s c r H : ℝ} {K : Set MHD.State}
    (hR : ∀ x, 0 < R x) (hSlope : ∀ x y, R x-R y ≤ |x-y|/2)
    (hr : 0 < r) (hSlab : ∀ x, |x-c| ≤ r → s < R x)
    (hOld : ∀ p ∈ Cauchy.under (longRoof R), p ∈ u.dom ∧ u.sol p ∈ K)
    (hBand : ∀ p : Space 2, s < time 2 p → time 2 p < s+H →
      |longitudinal 2 p-c| < r → p ∈ u.dom ∧ u.sol p ∈ K) :
    let R' := joined R s c r H
    (∀ x, 0 < R' x) ∧ (∀ x y, R' x-R' y ≤ |x-y|/2) ∧
      (∀ p ∈ Cauchy.under (longRoof R'), p ∈ u.dom ∧ u.sol p ∈ K) ∧
      (∀ t, t < s+H → ∀ x, 2*(t-s) < r-|x-c| → t < R' x) := by
  intro R'
  refine ⟨fun x => (hR x).trans_le (le_max_left _ _),joined_slope hSlope s c r H,?_,?_⟩
  · intro p hp
    by_cases ho : p ∈ Cauchy.under (longRoof R)
    · exact hOld p ho
    · have hz := joined_new hSlope hr hSlab hp ho
      have hbox := zone_in_rectangle hz
      exact hBand p hz.1 hbox.1.2 hbox.2
  · intro t ht₁ x hx
    apply lt_of_lt_of_le _ (le_max_right (R x) (tent s c r H x))
    change t < s+min H ((r-|x-c|)/2)
    rw [add_min,lt_min_iff]
    exact ⟨ht₁,by linarith only [hx]⟩

end MHDFourCusp.CollarRoof
end
#print axioms MHDFourCusp.CollarRoof.known_band_raises_roof
