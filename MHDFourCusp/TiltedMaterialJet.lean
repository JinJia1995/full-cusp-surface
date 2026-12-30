import MHDFourCusp.TiltedMaterialMetric
import MHDFourCusp.TiltedRowData

/-!
# The physical derivative of the metric from the clock parameters

The first component of the parameter triple is the normalized state.
Its U component is unchanged by normalization. On a cut with lapse
at least one half its first derivatives therefore control the physical
ones with a fixed numerical factor.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology
open PressureRows (Axis D HasD dy db clockChange)
open PressureEnergy (vec partialD partial_eq)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

theorem packed_U_derivative (h : d.Regular) (j : Index) :
    ‖D (Cartesian.e j) (d.q.U ∘ d.F) d.x‖ ≤ d.B := by
  let L := (ContinuousLinearMap.fst ℝ State (Normal.Geometry (Fin 2) × PressureWord.H)).comp
    (ContinuousLinearMap.fst ℝ Q (ℝ × (Axis → ℝ)))
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hθ : ContDiffAt ℝ ∞ d.θ d.x :=
    hz.prodMk (h.clock_smooth.prodMk (contDiffAt_pi.mpr h.slope_smooth))
  have hu := (HasD.eval (hθ.differentiableAt (by simp)) (Cartesian.e j)).linear L
  have hv : D (Cartesian.e j) (d.q.U ∘ d.F) d.x = (step j d.θ d.x).1.1 := hu.value
  rw [hv]
  exact (norm_fst_le (step j d.θ d.x).1).trans
    ((norm_fst_le (step j d.θ d.x)).trans (h.parameter_deriv j))

theorem physical_U_derivative (h : d.Regular) (hg : 1/2 ≤ d.g d.x) (j : PressureEnergy.Dir) :
    ‖D (vec j) d.q.U d.p‖ ≤ 3*d.B := by
  have hB : 0 ≤ d.B := (norm_nonneg _).trans (h.parameter_deriv none)
  have hU (i : Axis) := PressureRows.entrance_clock_native_gradient d.t dt db (dy i)
    d.d₀ d.g d.x d.q.U (d.q.U ∘ d.F) h.time h.normal (h.side i) h.clock.self_of_nhds.1
    h.clock.self_of_nhds.2.1 h.clock.self_of_nhds.2.2.1 h.lapse.ne'
    (h.smooth.valid.U_D' 0).diff EventuallyEq.rfl
  have ht : ‖D dt (d.q.U ∘ d.F) d.x‖ ≤ d.B := d.packed_U_derivative h none
  have hi : |(d.g d.x)⁻¹| ≤ 2 := by
    rw [abs_of_pos (inv_pos.mpr h.lapse),inv_le_iff_one_le_mul₀ h.lapse]
    linarith only [hg]
  cases j with
  | t =>
    change ‖D dt d.q.U (clockChange d.t dt d.g d.x + d.d₀)‖ ≤ _
    rw [(hU 0).1,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul hi ht (norm_nonneg _) (by norm_num)).trans (by linarith only [hB])
  | a =>
    change ‖D db d.q.U (clockChange d.t dt d.g d.x + d.d₀)‖ ≤ _
    rw [(hU 0).2.1]
    exact (d.packed_U_derivative h normalIndex).trans (by linarith only [hB])
  | y i =>
    have hs : |d.t d.x * D (dy i) d.g d.x / d.g d.x| ≤ 2 := by
      rw [div_eq_mul_inv,abs_mul]
      exact (mul_le_mul (axis_small h.tilt i) hi (abs_nonneg _) (by norm_num)).trans_eq
        (one_mul _)
    change ‖D (dy i) d.q.U (clockChange d.t dt d.g d.x + d.d₀)‖ ≤ _
    rw [(hU i).2.2]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact (add_le_add (d.packed_U_derivative h (sideIndex i))
      (mul_le_mul hs ht (norm_nonneg _) (by norm_num))).trans_eq (by ring)

theorem physical_metric_derivative (h : d.Regular) (hg : 1/2 ≤ d.g d.x) {H : ℝ}
    (hH : fieldDerivativeNorm metric (d.q.U d.p) ≤ H) :
    MetricDerivative d.G d.p (H*(3*d.B)) := by
  intro j
  have hu : DifferentiableAt ℝ d.q.U d.p := (h.smooth.valid.U_D' 0).diff
  have hm := (metric_smooth h.smooth.valid.ambient).differentiableAt (by simp)
  have hh := (HasD.eval hm (D (vec j) d.q.U d.p)).comp (HasD.eval hu (vec j))
  have he : partialD j d.f.A d.p =
      fderiv ℝ metric (d.q.U d.p) (D (vec j) d.q.U d.p) :=
    (partial_eq hh.diff j).trans hh.value
  change ‖partialD j d.f.A d.p‖ ≤ _
  rw [he]
  exact field_derivative_apply metric _ _ hH (d.physical_U_derivative h hg j)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
end
