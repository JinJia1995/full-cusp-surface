import MHDFourCusp.PrefixEndSigns
import MHDFourCusp.LowerMatrixFloor
import MHDFourCusp.CollarCutLabel

/-! Where the spatial cutoff is not one, the label is separated from
the axis by δ/2.  The entrance quadratic lower bound and the low-word
drift preserve a fixed positive spacing on this whole collar. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open PressureEnergy (Box event)

theorem collar_gap {i : Family} {b : Box} {f : PressureRows.Chart} {v : ℝ → ℝ} {ε δ : ℝ}
    (hd : 0 < δ) (hχ : b.χ = cutoff δ) (h : Near b f ε)
    (s : Strip b f v) (floor : LowerMatrix.Face b f (lower i))
    (hm : 2*ε^5 ≤ lower i*δ^2/8) :
    ∀ t ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi,
      b.weight z < 1 ∨ b.slope z ≠ 0 → lower i*δ^2/8 ≤ f.J (event t z) := by
  intro t ht z hz hz'
  have he := cutoff_collar_label hd hχ hz'
  have hsq := pow_le_pow_left₀ (half_pos hd).le he 2
  rw [sq_abs] at hsq
  have h₁ := mul_le_mul_of_nonneg_left hsq (lower_pos i).le
  have h₂ := floor z hz
  have hh := abs_le.mp (h.spacing_jet s ht hz [] (by decide))
  change -(2*ε^5) ≤ f.J (event t z) - f.J (event b.start z) ∧ _ at hh
  linarith only [h₁,h₂,hm,hh.1]

theorem collar_gap_eventually (i : Family) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 2*ε^5 ≤ lower i*δ^2/8 := by
  have hc : ContinuousAt (fun ε : ℝ => 2*ε^5) 0 := by fun_prop
  have hpos : 0 < lower i*δ^2/8 := div_pos (mul_pos (lower_pos i) (pow_pos hd 2)) (by norm_num)
  exact (eventually_nhdsWithin_of_eventually_nhds
    (hc.eventually_lt continuousAt_const (by simpa using hpos))).mono fun _ h => h.le

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.collar_gap
