import MHDFourCusp.TiltedSpatialPointwise

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

def spatialBudget (K : ℝ) : ℝ :=
  K ^ 2 * (K * (K + K ^ 3) + (K + 3 * K ^ 3))

theorem spatialBudget_controls (c : SmallFrozen.Coeff)
    (A D U V : Grad Q →L[ℝ] Rows) (l dl : ℝ) (a b : Fin 2 → ℝ) {K H : ℝ}
    (hK : 1 ≤ K) (hH : 0 ≤ H) (hHK : H ≤ K)
    (hA : ‖A‖ ≤ K) (hD : ‖D‖ ≤ K) (hU : ‖U‖ ≤ K) (hV : ‖V‖ ≤ K)
    (hl : |l| ≤ K) (hdl : |dl| ≤ K)
    (ha : 1 + ∑ i, |a i| ≤ K) (hb : ∑ i, |b i| ≤ K)
    (hf : ‖frozenFineCLM c‖ ≤ K) (hr : ‖frozenRoughCLM c‖ ≤ K) (hfine : ‖fine‖ ≤ K) :
    let sa : ℝ := 1 + ∑ i, |a i|
    let sb : ℝ := ∑ i, |b i|
    let mD := ‖D‖ + |l| * (sa * ‖D‖ + sb * ‖A‖) + |dl| * sa * ‖A‖
    let mU := ‖U‖ + |l| * sa * ‖U‖
    let mV := ‖V‖ + |l| * (sa * ‖V‖ + sb * ‖U‖) + |dl| * sa * ‖U‖
    0 ≤ spatialBudget K ∧
    ‖frozenFineCLM c‖ * ‖fine‖ * mD ≤ spatialBudget K ∧
    ‖frozenFineCLM c‖ * ‖fine‖ * (H * mU + mV) ≤ spatialBudget K ∧
    ‖frozenRoughCLM c‖ * mD ≤ spatialBudget K := by
  dsimp only
  have hk0 : 0 ≤ K := zero_le_one.trans hK
  let sa : ℝ := 1 + ∑ i, |a i|
  let sb : ℝ := ∑ i, |b i|
  have hs : 0 ≤ sa := by dsimp [sa]; positivity
  have hb0 : 0 ≤ sb := by dsimp [sb]; positivity
  change sa ≤ K at ha
  change sb ≤ K at hb
  let mD := ‖D‖ + |l| * (sa * ‖D‖ + sb * ‖A‖) + |dl| * sa * ‖A‖
  let mU := ‖U‖ + |l| * sa * ‖U‖
  let mV := ‖V‖ + |l| * (sa * ‖V‖ + sb * ‖U‖) + |dl| * sa * ‖U‖
  have hmD : mD ≤ K + 3*K^3 := by
    calc
      mD ≤ K + K*(K*K+K*K) + K*K*K := by dsimp [mD]; gcongr
      _ = _ := by ring
  have hmU : mU ≤ K + K^3 := by
    calc
      mU ≤ K + K*K*K := by dsimp [mU]; gcongr
      _ = _ := by ring
  have hmV : mV ≤ K + 3*K^3 := by
    calc
      mV ≤ K + K*(K*K+K*K) + K*K*K := by dsimp [mV]; gcongr
      _ = _ := by ring
  have hmD0 : 0 ≤ mD := by dsimp [mD]; positivity
  have hmU0 : 0 ≤ mU := by dsimp [mU]; positivity
  have hmV0 : 0 ≤ mV := by dsimp [mV]; positivity
  have ht : 0 ≤ K * (K + K^3) := by positivity
  change 0 ≤ spatialBudget K ∧ ‖frozenFineCLM c‖ * ‖fine‖ * mD ≤ spatialBudget K ∧
    ‖frozenFineCLM c‖ * ‖fine‖ * (H * mU + mV) ≤ spatialBudget K ∧
    ‖frozenRoughCLM c‖ * mD ≤ spatialBudget K
  refine ⟨by unfold spatialBudget; positivity, ?_, ?_, ?_⟩
  · calc
      _ ≤ K*K*(K+3*K^3) := by gcongr
      _ ≤ K*K*(K*(K+K^3)+(K+3*K^3)) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) (mul_nonneg hk0 hk0)
      _ = spatialBudget K := by unfold spatialBudget; ring
  · calc
      _ ≤ K*K*(K*(K+K^3)+(K+3*K^3)) := by gcongr
      _ = spatialBudget K := by unfold spatialBudget; ring
  · calc
      _ ≤ K*(K+3*K^3) := by gcongr
      _ ≤ K*K*(K+3*K^3) := by
        exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ K*K*(K*(K+K^3)+(K+3*K^3)) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ht) (mul_nonneg hk0 hk0)
      _ = spatialBudget K := by unfold spatialBudget; ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
