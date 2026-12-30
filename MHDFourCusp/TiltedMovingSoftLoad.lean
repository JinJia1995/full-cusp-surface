import MHDFourCusp.TiltedMovingSoftSide
import MHDFourCusp.TiltedMovingSoftWeak

/-!
# Summing the physical transverse load at the derivative weight
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open Joint.Higher (plainSize plain_geometry_and_state)
open scoped ContDiff

namespace NativeData
variable (d : NativeData) {w : ℝ}

theorem weak_word_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U)
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x))
    (α : Word) (hα : α ∈ d.I) :
    totalLoad d.G (d.W α) d.p (d.g d.x) ((d.weighted w).u α) ≤
      d.weakWordCost * w ^ (-(3:ℝ)/10) * (d.plain w) := by
  let b := c d.q d.p
  let X := Graph.diff (d.W α) d.p
  have hc := side_curl_at d.q d.t d.d₀ d.g d.x α d.N w d.ε
    h.time h.normal h.side h.clock_smooth hgi h.inverse (h.clock.mono fun _ hy => hy.2.1)
    (h.clock.mono fun _ hy => hy.2.2.1) h.smooth hw.1 h.amp.le hw.2 (h.lower.le.trans h.min) h.spacing (d.orders hα).2.2
  have hc' : w ^ (power α + 3/10) * curlSize d.J d.ε 0 (transverseCurlK X)
      (fun i j => (X (.y i)).w j - (X (.y j)).w i) ≤ d.weakCurlCost * (d.plain w) := by
    unfold weakCurlCost
    rw [mul_assoc _ (normalClockSize _ _ _ _)]
    exact hc
  have he := side_error_size b X h.physical.one h.amp.le h.amp_le h.spacing
    h.physical.C h.physical.V (Real.rpow_nonneg hw.1.le _) (d.weak_projection_at h hw hlow α hα) hc'
  exact total_load_shift d.G (d.W α) d.p (d.g d.x) hw.1 h.lapse_le he

theorem totalLoad_sharp_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U)
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x)) :
    (∑ α ∈ d.I, totalLoad d.G (d.W α) d.p (d.g d.x) ((d.weighted w).u α)) ≤
      d.totalLoadCost * w ^ (-(3:ℝ)/10) * (d.plain w) := by
  refine (Finset.sum_le_sum (fun α hα => d.weak_word_at h hw hlow hgi α hα)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold totalLoadCost
  ring

end NativeData

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.weak_word_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.totalLoad_sharp_at
