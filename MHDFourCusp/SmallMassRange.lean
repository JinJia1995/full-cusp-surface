import MHDFourCusp.EntranceCellSpectrum
import MHDFourCusp.SmallCoefficient

/-!
# A fixed compact set for the pressure norm

After dividing the residual by ε, its norm is at most J ε, where
J denotes the constant in the low derivative estimates. The state
and the spacing and tilt are unchanged. The maximum product norm
therefore requires only the larger of the two original bounds.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box)
open MHD.PressureEnergy.Solution (Bounds)
open SmallCoefficient (Low)
open LowerMatrix (normalized)
open Cusp.Equivalence (Compare)

variable {i : Family} {κ H E J ε D c₀ : ℝ} {b : Box} {q : PressureRows.Chart} {cut : ℝ → ℝ}

theorem normalized_range (he : 0 < ε) (hu : ε ≤ 1)
    (h : Top.Tube b q cut rest κ E D c₀) (hj : b.On (fun z => Low q z ε J)) :
    b.On (fun z => normalized ε (state q z) ∈ rangeSet κ (max E J)) := by
  intro s hs z hz
  refine ⟨Metric.mem_closedBall.mpr ?_,h.close s hs z hz⟩
  rw [dist_zero_right]
  have hq := h.bounded s hs z hz
  have hr := (hj s hs z hz).residual
  have hJ : 0 ≤ J :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hr) (pow_pos he _)
  have hw : ‖ε⁻¹ • (state q (PressureEnergy.event s z)).2.2‖ ≤ J := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,
      mul_comm ε J]
    exact hr.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.le hu (by decide)) hJ)
  rw [normalized,Prod.norm_def,max_le_iff]
  refine ⟨((norm_fst_le _).trans hq).trans (le_max_left _ _),?_⟩
  rw [Prod.norm_def,max_le_iff]
  exact ⟨
    ((norm_fst_le _).trans ((norm_snd_le _).trans hq)).trans (le_max_left _ _),
    hw.trans (le_max_right _ _)⟩

end MHDFourCusp.Terminal.EntranceCell
end
