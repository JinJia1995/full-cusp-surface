import MHDFourCusp.TiltedVectorDatum

/-! The native slice parameter is five, but the density is the sum of
the spatial words through order six. This adapter takes the word bounds
on the three-dimensional datum, before extension in graph time. -/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set Chain
open Divergence (Point)
open scoped ContDiff

private abbrev es (j : Fin 3) : Space := Pi.single j 1
private abbrev W := Cell.spatialWords (none : Cartesian.Index 2) 6

/-- A uniform bound for the six spatial words supplies a single native
energy budget, including the three passive graph slopes. -/
theorem uniform_budget_of_spatial_words {I : Type} {K : Set State}
    {R : I → Space → ℝ} {g : I → Datum} {L A : ℝ} (hA : 0 ≤ A)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (htail : ∀ i (z : Point), L < |Cartesian.longitudinal 2 z| →
      input (R i) (g i) z = base z)
    (hstate : ∀ i x, g i x ∈ K)
    (hslope : ∀ i x, slopeSize (grad (R i) x) ≤ 9/16)
    (hword : ∀ i (α : List (Fin 3)), α.length ≤ 6 → ∀ x,
      ‖mixed es α (profile (R i) (g i)) x -
        mixed es α (fun _ : Space => Aug.pair rest 0) x‖ ≤ A) :
    ∃ B ≥ (0:ℝ), ∀ i, Bound K B (R i) (g i) := by
  let C : ℝ := (W.card : ℝ) * A^2
  obtain ⟨B,hB,h ⟩ := uniform_compact_input_bound (K := K) (L := L)
    (C := C) (by dsimp [C]; positivity)
  refine ⟨B,hB,fun i => h (R i) (g i) (hR i) (hg i) (htail i) (hstate i) (hslope i) ?_⟩
  intro y
  let z := datumAx.cylinder 0 y
  have hP := profile_smooth (hR i) (hg i)
  change (∑ β ∈ W, ‖mixed Cartesian.e β (input (R i) (g i)) z -
    mixed Cartesian.e β base z‖^2) ≤ C
  calc
    _ ≤ ∑ _ ∈ W, A^2 := by
      apply Finset.sum_le_sum
      intro β hβ
      obtain ⟨α,hα,rfl⟩ := Cartesian.spatial_letters 6 β hβ
      change ‖mixed Cartesian.e (α.map some) (Cartesian.lift (profile (R i) (g i))) z -
        mixed Cartesian.e (α.map some) (Cartesian.lift (fun _ : Space => Aug.pair rest 0)) z‖^2 ≤ A^2
      rw [Cartesian.mixed_lift hP,Cartesian.mixed_lift contDiff_const]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hword i α hα (Cartesian.spaceProj 2 z)) 2
    _ = C := by simp [C,nsmul_eq_mul]

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.uniform_budget_of_spatial_words
