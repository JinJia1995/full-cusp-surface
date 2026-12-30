import MHDFourCusp.ClockVariationCell

/-! The cutoff is constant on the middle half of the cell. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD ClockVariation
open PressureEnergy (Box)

theorem cutoff_collar_label {b : Box} {δ : ℝ} (hd : 0 < δ) (hχ : b.χ = cutoff δ)
    {z : PressureEnergy.Space} (h : b.weight z < 1 ∨ b.slope z ≠ 0) :
    δ/2 ≤ |z 0| := by
  by_contra! hlt
  have hconst : cutoff δ =ᶠ[𝓝 (z 0)] fun _ => (1:ℝ) := by
    filter_upwards [((continuous_abs.continuousAt : ContinuousAt (fun x : ℝ => |x|) (z 0)).eventually_lt
      continuousAt_const hlt)] with l hl
    exact cutoff_one hd hl.le
  have hval : (cutoff δ) (z 0) = 1 := hconst.eq_of_nhds
  have hd' : deriv (cutoff δ) (z 0) = 0 := by rw [hconst.deriv_eq]; simp
  rcases h with h|h
  · unfold Box.weight at h
    rw [hχ,hval] at h
    norm_num at h
  unfold Box.slope at h
  rw [hχ,hd',mul_zero] at h
  exact h rfl

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.cutoff_collar_label
