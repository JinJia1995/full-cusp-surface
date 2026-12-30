import MHDFourCusp.TiltedClockCurl
import MHDFourCusp.TiltedCurlWord
import MHDFourCusp.TiltedMetricSlope

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open scoped ContDiff

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The normal/side compatibility defect, with its full sign. -/
theorem divided_normal_curl (l : Point → ℝ) (i b : Index) (J K : Point → F)
    (α : Word) {x : Point} (hl : ContDiffAt ℝ ∞ l x)
    (hJ : ContDiffAt ℝ ∞ J x) (hK : ContDiffAt ℝ ∞ K x)
    (hzero : step b K =ᶠ[𝓝 x] dividedClockStep l i J) :
    step b (jet α K) x - dividedClockStep l i (jet α J) x =
      -lowerClock l α (step none J) x := by
  have h := divided_clock_commutator l i J α hl hJ
  rw [← commute hK α b, (jet_congr hzero α).self_of_nhds]
  rw [← h]
  abel

/-- The two side derivatives do not commute with taking the word;
only their action on the original uncommuted fields is assumed equal. -/
theorem divided_side_curl (l l' : Point → ℝ) (i j : Index) (W W' : Point → F)
    (α : Word) {x : Point} (hl : ContDiffAt ℝ ∞ l x) (hl' : ContDiffAt ℝ ∞ l' x)
    (hW : ContDiffAt ℝ ∞ W x) (hW' : ContDiffAt ℝ ∞ W' x)
    (hzero : dividedClockStep l i W' =ᶠ[𝓝 x] dividedClockStep l' j W) :
    dividedClockStep l i (jet α W') x - dividedClockStep l' j (jet α W) x =
      lowerClock l α (step none W') x - lowerClock l' α (step none W) x := by
  rw [← divided_clock_commutator l i W' α hl hW',
    ← divided_clock_commutator l' j W α hl' hW,
    (jet_congr hzero α).self_of_nhds]
  abel

namespace Recovery.Product
open PressureRows (Chart)

/-- When a correction is in the M image, the singular part of the B
test drops out of its quadratic pairing. -/
theorem corrected_test_M_image (q : Chart) (x : Point) (hv : q.Valid x)
    (u : TimeData) (i : Fin 2) (r : State) :
    let c := (symbols q.e).coeff (pack (q.data x))
    metric (q.U x) (Corrected.B c u i) (c.M r) =
      metric (q.U x) (c.Y u i) (c.M r) := by
  let c := (symbols q.e).coeff (pack (q.data x))
  have hkernel : c.M c.R = 0 := hv.base.eigen
  have hm : metric (q.U x) c.R (c.M r) = 0 := by
    change metric (q.frame x).U c.R ((q.frame x).M r) = 0
    rw [metric_comm (q.frame x).U c.R ((q.frame x).M r),
      frame_M_metric_symm (q.frame x) hv.ambient r c.R]
    change metric (q.U x) (c.M c.R) r = 0
    rw [hkernel,map_zero,ContinuousLinearMap.zero_apply]
  change metric (q.U x) (Corrected.B c u i) (c.M r) =
    metric (q.U x) (c.Y u i) (c.M r)
  unfold Corrected.B
  simp only [map_sub,map_smul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
  change metric (q.U x) (c.Y u i) (c.M r) -
    (u.k i / c.J) • metric (q.U x) c.R (c.M r) =
      metric (q.U x) (c.Y u i) (c.M r)
  rw [hm,smul_zero,sub_zero]

end Recovery.Product
end MHDFourCusp.MHD.PressureWord
