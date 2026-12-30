import MHDFourCusp.TiltedFullNormAdapter

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

/-- The frozen tests of two fixed MHD word arrays. Only the fine state
test needs the explicit spacing product. -/
theorem fullFrozenBounds (c : SmallFrozen.Coeff)
    (A D U V : Grad Q →L[ℝ] Rows) (l dl : ℝ) (a b : Fin 2 → ℝ)
    (ξG ξX : Grad Q) {J dJ H : ℝ}
    (hJ : 0 ≤ J) (hJ1 : J ≤ 1) (hdJ : |dJ| ≤ H * Real.sqrt J) :
    let sa : ℝ := 1 + ∑ i, |a i|
    let sb : ℝ := ∑ i, |b i|
    let mD := ‖D‖ + |l| * (sa * ‖D‖ + sb * ‖A‖) + |dl| * sa * ‖A‖
    let mU := ‖U‖ + |l| * sa * ‖U‖
    let mV := ‖V‖ + |l| * (sa * ‖V‖ + sb * ‖U‖) + |dl| * sa * ‖U‖
    ‖frozenFineTest c (fullChange A D l dl a b ξG)‖ ≤
      (‖frozenFineCLM c‖ * ‖fine‖ * mD) * ‖ξG‖ ∧
    ‖frozenFineCLM c
      (dJ • fine (fullValue U l a ξX) + J • fine (fullChange U V l dl a b ξX))‖ ≤
      (‖frozenFineCLM c‖ * ‖fine‖ * (H * mU + mV)) * (Real.sqrt J * ‖ξX‖) ∧
    ‖frozenRoughTest c (fullChange A D l dl a b ξG)‖ ≤
      (‖frozenRoughCLM c‖ * mD) * ‖ξG‖ ∧
    ‖frozenRoughTest c (fullChange A D l dl a b ξX)‖ ≤
      (‖frozenRoughCLM c‖ * mD) * ‖ξX‖ := by
  dsimp only
  have hG := fullChange_bound A D l dl a b ξG
  have hX := fullChange_bound A D l dl a b ξX
  have hU := fullValue_bound U l a ξX
  have hV := fullChange_bound U V l dl a b ξX
  have fromFine (r : Rows) {B : ℝ} (h : ‖r‖ ≤ B) : ‖fine r‖ ≤ ‖fine‖ * B :=
    (fine.le_opNorm r).trans (mul_le_mul_of_nonneg_left h (norm_nonneg fine))
  have fromRough (r : Rows) {B : ℝ} (h : ‖r‖ ≤ B) :
      ‖frozenRoughTest c r‖ ≤ ‖frozenRoughCLM c‖ * B := by
    rw [← frozenRoughCLM_apply]
    exact ((frozenRoughCLM c).le_opNorm r).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg (frozenRoughCLM c)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← frozenFineCLM_apply]
    exact (((frozenFineCLM c).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (fromFine _ hG) (norm_nonneg (frozenFineCLM c)))).trans
        (le_of_eq (by ring))
  · exact (fine_state_test_sqrt (frozenFineCLM c) _ _ hJ hJ1 hdJ
      (fromFine _ hU) (fromFine _ hV)).trans (le_of_eq (by ring))
  · exact (fromRough _ hG).trans (le_of_eq (by ring))
  · exact (fromRough _ hX).trans (le_of_eq (by ring))

end MHDFourCusp.MHD.PressureWord.Recovery.Product
