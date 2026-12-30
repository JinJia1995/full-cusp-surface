import MHDFourCusp.GeneralParityPulses

/-!
# Four equal compression rates with prescribed choices of minimizing labels
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.EqualRates
open Set Filter Topology
open scoped ContDiff
variable (σ : Signs)

theorem projection_weighted (b : ↥fields) (i : Family) (x : ℝ) :
    genuine i (background b) * projection b (pulse σ b) i x = σ.value i * Bump.ψ x := by
  rw [projection,pulse,direction,map_smul,PlaneBlock.row_synth (background_oblique b.property),
    smul_eq_mul]
  calc
    _ = (genuine i (background b) * (genuine i (background b))⁻¹) *
        (σ.value i * Bump.ψ x) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (genuine_ne i (background_oblique b.property)),one_mul]

theorem compress (b : ↥fields) (i : Family) :
    compression (background b) (pulse σ b) i = fun x => σ.value i * deriv Bump.ψ x := by
  funext x
  change genuine i (background b) * deriv (projection b (pulse σ b) i) x = _
  have hd := (projection_smooth (plane σ b) b i).differentiable (by simp) x
  rw [← (hd.hasDerivAt.const_mul (genuine i (background b))).deriv,
    funext (projection_weighted σ b i),
    ((Bump.smooth.differentiable (by simp) x).hasDerivAt.const_mul _).deriv]

def label (i : Family) := σ.value i * Bump.q

theorem minimum (b : ↥fields) (i : Family) (x : ℝ) (h : x ≠ label σ i) :
    compression (background b) (pulse σ b) i (label σ i) <
      compression (background b) (pulse σ b) i x := by
  rw [compress]
  simpa only [mul_one] using (Bump.compression one_pos (σ.unit i)).2.1 x h

theorem curvature (b : ↥fields) (i : Family) :
    0 < deriv (deriv (compression (background b) (pulse σ b) i)) (label σ i) := by
  rw [compress]
  simpa only [mul_one,label] using (Bump.compression one_pos (σ.unit i)).2.2.2

theorem common_rate (b : ↥fields) (i : Family) : rate b (pulse σ b) i = Bump.m := by
  rw [rate_at (a := label σ) i (minimum σ b i), compress, neg_eq_iff_eq_neg]
  simpa only [mul_one,label] using (Bump.compression one_pos (σ.unit i)).1

theorem common_time (b : ↥fields) (i : Family) : arrival b (pulse σ b) i = 1 / Bump.m := by
  rw [arrival, common_rate]

theorem separated (b : ↥fields) (i j : Family) (h : i ≠ j) :
    2*|arrival b (pulse σ b) i-arrival b (pulse σ b) j| <
      |c b i*arrival b (pulse σ b) i-c b j*arrival b (pulse σ b) j| := by
  rw [common_time, common_time, sub_self, abs_zero, mul_zero, ← sub_mul, abs_mul]
  exact mul_pos (lt_trans (by norm_num : (0:ℝ) < 3/4)
    (characteristic_gap h (background_mem b.property))) (abs_pos.mpr (one_div_pos.mpr Bump.m_pos).ne')

theorem positive (b : ↥fields) (i : Family) : 0 < rate b (pulse σ b) i := by
  rw [common_rate]
  exact Bump.m_pos

end MHDFourCusp.MHD.General.EqualRates
end
#print axioms MHDFourCusp.MHD.General.EqualRates.projection_weighted
#print axioms MHDFourCusp.MHD.General.EqualRates.compress
#print axioms MHDFourCusp.MHD.General.EqualRates.minimum
#print axioms MHDFourCusp.MHD.General.EqualRates.curvature
#print axioms MHDFourCusp.MHD.General.EqualRates.common_rate
#print axioms MHDFourCusp.MHD.General.EqualRates.common_time
#print axioms MHDFourCusp.MHD.General.EqualRates.separated
#print axioms MHDFourCusp.MHD.General.EqualRates.positive
