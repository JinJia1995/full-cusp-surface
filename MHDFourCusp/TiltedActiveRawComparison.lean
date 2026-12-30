import MHDFourCusp.TiltedActiveRawRate

/-! Bootstrap the active lower compression rate using changes in the
raw numerator from the same label at the entrance. No estimate of
a divided residual at the active cut enters this comparison. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart D HasD db)

def rawRateNumerator (q : Chart) (p : Point) : ℝ :=
  D db (rawNormalFlux q) p - (q.frame p).ΛU (rawNormalError q p)

theorem rawRateNumerator_at_entry (q : Chart) (p : Point) (h : q.Valid p) :
    rawRateNumerator q p =
      q.J p * (D db (fun y => (q.frame y).σ) p - (q.frame p).ΛU (q.frame p).V) +
        D db q.J p * (q.frame p).σ := by
  rw [rawRateNumerator, rawNormalFlux_derivative q h,
    rawNormalError_eq q h.positive.ne', map_smul]
  simp only [smul_eq_mul]
  ring

/-- The numerator in the active rate really is a function of second
raw jets. The derivatives of the pencil use only the U and K slots
of the indicated word, while the divergence uses the U and W slots. -/
theorem rawRateNumerator_formula (q : Chart) (p : Point) (h : q.Valid p) :
    let f := q.frame p
    let a := q.jet db p
    let Z := rawNormalError q p
    rawRateNumerator q p =
      -(f.ℓ (f.M' a Z + f.M (D db (D db q.U) p - f.R' a) +
        (a.J • f.div f.W + q.J p • (f.change a.U + f.div a.W)))) - f.ΛU Z := by
  dsimp only
  have hZ : HasD p db (rawNormalError q)
      (D db (D db q.U) p - (q.frame p).R' (q.jet db p)) :=
    (HasD.mixed h.state_smooth db db).sub (h.R_D db)
  have hflux := (((h.M_D db).apply hZ).add ((h.J_D db).smul (h.div_D db))).linear (-q.e.ℓ)
  unfold rawRateNumerator
  change D db (rawNormalFlux q) p - (q.frame p).ΛU (rawNormalError q p) = _
  exact congrArg (fun w : ℝ => w - (q.frame p).ΛU (rawNormalError q p)) hflux.value

/-- Compare the exact active-label rate with the original incoming
slice at the same label. Small (J) at that earlier slice may follow
from raw spacing drift; the earlier label need not minimize there. -/
theorem active_rate_of_raw_drift (q : Chart) (p p₀ : Point)
    (h₀ : q.Valid p₀)
    {room Δj R S H Δ G km v κ : ℝ}
    (hR : 0 ≤ R) (hG : 0 ≤ G) (hH : 0 ≤ H) (hS : 0 ≤ S)
    (hJ₀ : q.J p₀ ≤ room+Δj)
    (hreg₀ : |D db (fun y => (q.frame y).σ) p₀ - (q.frame p₀).ΛU (q.frame p₀).V| ≤ R)
    (hsig₀ : |(q.frame p₀).σ| ≤ S) (hgrad₀ : |D db q.J p₀| ≤ H*Real.sqrt (q.J p₀))
    (hdrift : |rawRateNumerator q p - rawRateNumerator q p₀| ≤ Δ)
    {branch lapse : ℝ} (hbranch : km ≤ branch) (hlapse : |lapse| ≤ G)
    (hActive : v = branch + lapse * rawRateNumerator q p)
    (hroom : κ + G*(Δ+R*(room+Δj)+H*S*Real.sqrt (room+Δj)) ≤ km) :
    κ ≤ v := by
  have hu : 0 ≤ room+Δj := h₀.positive.le.trans hJ₀
  have hgrad : |D db q.J p₀| ≤ H*Real.sqrt (room+Δj) :=
    hgrad₀.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hJ₀) hH)
  have hF₀ : |rawRateNumerator q p₀| ≤ R*(room+Δj)+H*S*Real.sqrt (room+Δj) := by
    rw [rawRateNumerator_at_entry q p₀ h₀]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg h₀.positive.le]
    have h₁ := mul_le_mul hJ₀ hreg₀ (abs_nonneg _) hu
    have h₂ := mul_le_mul hgrad hsig₀ (abs_nonneg _) (mul_nonneg hH (Real.sqrt_nonneg _))
    calc
      _ ≤ (room+Δj)*R + (H*Real.sqrt (room+Δj))*S := add_le_add h₁ h₂
      _ = _ := by ring
  have hF : |rawRateNumerator q p| ≤ Δ+R*(room+Δj)+H*S*Real.sqrt (room+Δj) := by
    have hsum := abs_add_le (rawRateNumerator q p - rawRateNumerator q p₀) (rawRateNumerator q p₀)
    rw [sub_add_cancel] at hsum
    exact hsum.trans ((add_le_add hdrift hF₀).trans_eq (by ring))
  have hl : |lapse * rawRateNumerator q p| ≤ G*(Δ+R*(room+Δj)+H*S*Real.sqrt (room+Δj)) := by
    rw [abs_mul]
    exact mul_le_mul hlapse hF (abs_nonneg _) hG
  have herr := (neg_le_neg hl).trans (neg_abs_le (lapse*rawRateNumerator q p))
  linarith only [hActive,herr,hbranch,hroom]

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.active_rate_of_raw_drift

#print axioms MHDFourCusp.MHD.PressureWord.Top.rawRateNumerator_formula
