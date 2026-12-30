import MHDFourCusp.FieldScale

/-!
# An explicit enclosure for the displacement of the standard pressure bump
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory

theorem conversion_identity :
    ν ψ q = -(sigma ψ q b₀ / (commonTime ψ q * ψ q)) * conversion := by
  have ht := bump.time_positive
  have hp := bump.height bump_nonnegative
  have hc := coefficient_pos critical_mem bump.amplitude
  rw [ν,displacement,conversion]
  field_simp
  ring

theorem displacement_interval :
    5302220/100000000 ≤ ν ψ q ∧ ν ψ q ≤ 5335328/100000000 := by
  have e := shift_bounds
  unfold Milli at e
  norm_num at e
  have h : 1210/1000 ≤ -(sigma ψ q b₀ / (commonTime ψ q * ψ q)) ∧
      -(sigma ψ q b₀ / (commonTime ψ q * ψ q)) ≤ 1217/1000 := by
    constructor <;> linarith only [e]
  rw [conversion_identity]
  obtain ⟨lo,hi⟩ := conversion_bounds
  have ht := (show (0:ℝ) < 1210/1000 by norm_num).trans_le h.1
  have hc := (show (0:ℝ) < 4382/100000 by norm_num).trans_le lo
  constructor
  · linarith only [mul_le_mul h.1 lo (by norm_num) ht.le]
  · linarith only [mul_le_mul h.2 hi hc.le (by norm_num)]

theorem bump_numbers :
    102451/100000 < b₀ ∧ b₀ < 102453/100000 ∧
    530/10000 < ν ψ q ∧ ν ψ q < 534/10000 := by
  refine ⟨critical_bounds.1,critical_bounds.2,?_,?_⟩ <;>
    linarith only [displacement_interval.1,displacement_interval.2]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.conversion_identity
#print axioms MHDFourCusp.MHD.General.SingleBump.displacement_interval
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_numbers
