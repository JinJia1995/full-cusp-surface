import MHDFourCusp.TiltedMaterialCorrection
import MHDFourCusp.TiltedMaterialDirection
import MHDFourCusp.TiltedMaterialJet
import MHDFourCusp.TiltedRowData

/-!
# Recovering the transport hypotheses from the native data

The test controls the metric comparison and the projection. The
derivative bounds use only a physical first-jet bound, the spatial
spacing bound, and the derivative of the clock parameters already
used for the native row.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology
open PressureRows (Axis D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

def geometryConstant := geometryCost d.P d.G₀ d.B d.H₁
def transportConstant (H : ℝ) := cutCost d.P d.geometryConstant H
def projectionConstant := Real.sqrt (d.L^2*d.M)
def correctionConstant (H : ℝ) := correctionCost d.A₀ d.P H d.L

theorem material_geometry (h : d.Regular) : CutGeometry d.q d.t d.d₀ d.g d.x d.geometryConstant := by
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hθ : ContDiffAt ℝ ∞ d.θ d.x :=
    hz.prodMk (h.clock_smooth.prodMk (contDiffAt_pi.mpr h.slope_smooth))
  exact cut_geometry d.zN h.amp_le h.physical h.drift h.tilt h.lapse_le h.spacing_nonneg
    h.spacing_deriv (hθ.differentiableAt (by simp)) h.parameter_deriv

theorem material_transport (h : d.Regular) {H : ℝ}
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x))
    (hz : ∀ᶠ y in 𝓝 d.x, ContDiffAt ℝ ∞ d.z y)
    (hf : d.G.FrameC1 d.p) (hH : MetricDerivative d.G d.p H) :
    TransportData d.q d.t d.d₀ d.g d.cut d.ν d.x d.m d.ε d.P d.A₀ (d.transportConstant H)
      d.projectionConstant := by
  have hg := h.clock_smooth.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
  have ht := h.clock.self_of_nhds.2.1
  have hb := h.clock.self_of_nhds.2.2.1
  have hu := (d.material_geometry h).bounds d.cut d.ν h.amp h.amp_le h.physical
    h.time h.normal h.side hg ht hb hf h.drift h.tilt hH
  exact ⟨h.amp,h.amp_le,h.lower,h.min,h.spacing,h.time,h.normal,h.side,hg,ht,hb,
    h.inverse,hgi.continuousAt,h.valid,hz,h.physical,h.drift,h.tilt,h.metric,hu,hf,
    Real.sqrt_nonneg _,entrance_lower_projection h.amp h.units h.test h.center
      (h.lower.le.trans h.min) h.spacing⟩

theorem material_correction (h : d.Regular) {H : ℝ}
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x))
    (hz : ∀ᶠ y in 𝓝 d.x, ContDiffAt ℝ ∞ d.z y)
    (hf : d.G.FrameC1 d.p) (hH : MetricDerivative d.G d.p H) :
    CorrectionBounds d.G d.t d.d₀ d.g d.x (d.correctionConstant H) := by
  have ht := d.material_transport h hgi hz hf hH
  exact ht.correction (zero_le_one.trans h.test.metric)
    (h.clock.mono fun _ v => v.2.2.1)
    (fun z => (h.test.form (d.zN d.x) h.center z).reverse) h.speed hH

theorem material_from_physical (h : d.Regular) {H D : ℝ}
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x))
    (hz : ∀ᶠ y in 𝓝 d.x, ContDiffAt ℝ ∞ d.z y) (hf : d.G.FrameC1 d.p)
    (hH : fieldDerivativeNorm metric (d.q.U d.p) ≤ H)
    (hD : 0 ≤ D) (hl : SmallCoefficient.Low d.q d.p d.ε D) :
    MetricDerivative d.G d.p (H*D) ∧
      TransportData d.q d.t d.d₀ d.g d.cut d.ν d.x d.m d.ε d.P d.A₀
        (d.transportConstant (H*D)) d.projectionConstant ∧
      CorrectionBounds d.G d.t d.d₀ d.g d.x (d.correctionConstant (H*D)) := by
  have hM := metric_derivative_low d.cut d.ν h.smooth hH hD h.amp_le hl
  exact ⟨hM,d.material_transport h hgi hz hf hM,d.material_correction h hgi hz hf hM⟩

/-- With a uniform lower lapse the native parameter bound already
controls the physical derivative of the metric. No separate chart
jet estimate is needed for this version. -/
theorem material_from_parameters (h : d.Regular) {H : ℝ} (hg : 1/2 ≤ d.g d.x)
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x))
    (hz : ∀ᶠ y in 𝓝 d.x, ContDiffAt ℝ ∞ d.z y) (hf : d.G.FrameC1 d.p)
    (hH : fieldDerivativeNorm metric (d.q.U d.p) ≤ H) :
    let H₀ := H * (3*d.B)
    MetricDerivative d.G d.p H₀ ∧
      TransportData d.q d.t d.d₀ d.g d.cut d.ν d.x d.m d.ε d.P d.A₀
        (d.transportConstant H₀) d.projectionConstant ∧
      CorrectionBounds d.G d.t d.d₀ d.g d.x (d.correctionConstant H₀) := by
  have hM := d.physical_metric_derivative h hg hH
  exact ⟨hM,d.material_transport h hgi hz hf hM,d.material_correction h hgi hz hf hM⟩

theorem material_frame (h : d.Regular) {δ : ℝ} (hc : LowerMatrix.Profile d.cut δ) :
    d.G.FrameC1 d.p :=
  (PressureEnergy.Solution.frame_C1 h.smooth.valid (cut := d.cut) hc.smooth.contDiffAt
    (h.smooth.speed.of_le (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))
    (h.smooth.vector.of_le (by simp)) d.ν).1

theorem material_from_profile (h : d.Regular) {H δ : ℝ} (hg : 1/2 ≤ d.g d.x)
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x))
    (hz : ∀ᶠ y in 𝓝 d.x, ContDiffAt ℝ ∞ d.z y) (hc : LowerMatrix.Profile d.cut δ)
    (hH : fieldDerivativeNorm metric (d.q.U d.p) ≤ H) :
    let H₀ := H * (3*d.B)
    MetricDerivative d.G d.p H₀ ∧
      TransportData d.q d.t d.d₀ d.g d.cut d.ν d.x d.m d.ε d.P d.A₀
        (d.transportConstant H₀) d.projectionConstant ∧
      CorrectionBounds d.G d.t d.d₀ d.g d.x (d.correctionConstant H₀) :=
  d.material_from_parameters h hg hgi hz (d.material_frame h hc) hH

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
end
