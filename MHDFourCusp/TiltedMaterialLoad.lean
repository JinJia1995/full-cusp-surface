import MHDFourCusp.TiltedMaterialCurl
import MHDFourCusp.TiltedMaterialProjectedRow
import MHDFourCusp.TiltedMaterialWeak
import MHDFourCusp.TiltedCurlPaidSideSource

/-!
# Closing the transverse load in the material background

Both the normalized source and the genuine transverse curl are
estimated on the same physical word. The sharper bound loses 3/10.
A second statement uses the common exponent 9/10 of the material
background to allow a single integrable weight in the sum.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Axis D dy db clockChange)
open PressureEnergy (Graph)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

theorem side_projection_residual (b : SmallFrozen.Coeff) (i : Axis)
    {P w J C K S : ℝ} {a y : Rows} (hV : ‖b.V‖ ≤ P) (hw : 0 ≤ w)
    (ha : w * (Real.sqrt J * ‖a‖) ≤ C*S)
    (hy : w * (Real.sqrt J * ‖y‖) ≤ K*S) :
    w * (Real.sqrt J * ‖sideProjection b i (a-y)‖) ≤ (1+P) * (C+K) * S := by
  have hP := (norm_nonneg _).trans hV
  have hr := Real.sqrt_nonneg J
  have h₀ := (sideProjection_bound b i hV (a-y)).trans
    (mul_le_mul_of_nonneg_left (norm_sub_le a y) (by positivity))
  calc
    _ ≤ w * (Real.sqrt J * ((1+P)*(‖a‖ + ‖y‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₀ hr) hw
    _ = (1+P) * (w*(Real.sqrt J*‖a‖) + w*(Real.sqrt J*‖y‖)) := by ring
    _ ≤ (1+P) * (C*S + K*S) :=
      mul_le_mul_of_nonneg_left (add_le_add ha hy) (by positivity)
    _ = _ := by ring

theorem total_load_shift (G : Graph) (W : Point → PressureEnergy.Col)
    (p : Point) (g : ℝ) {m G₀ D S r : ℝ} (hm : 0 < m) (hg : |g| ≤ G₀)
    (he : (∑ i, m ^ (r+3/10) * (Real.sqrt (G.fields.J p) *
      ‖transverseError G W p i‖)) ≤ D*S) :
    totalLoad G W p g (m ^ r) ≤ G₀ * D * m ^ (-(3:ℝ)/10) * S := by
  have hu : 0 ≤ m ^ (-(3:ℝ)/10) := Real.rpow_nonneg hm.le _
  have hr : 0 ≤ m ^ r := Real.rpow_nonneg hm.le _
  have hw : m ^ (-(3:ℝ)/10) * m ^ (r+3/10) = m ^ r := by
    rw [← Real.rpow_add hm]
    congr 1
    ring
  let T i := Real.sqrt (G.fields.J p) * ‖transverseError G W p i‖
  have h₀ : (∑ i, m ^ r * T i) ≤ m ^ (-(3:ℝ)/10) * (D*S) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hu)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← mul_assoc (m ^ (-(3:ℝ)/10)),hw]
  have hG₀ := (abs_nonneg g).trans hg
  unfold totalLoad transverseLoad weightedNorm
  rw [← Finset.mul_sum]
  refine (mul_le_mul hg h₀ (Finset.sum_nonneg fun i _ =>
    mul_nonneg hr (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))) hG₀).trans_eq ?_
  ring

namespace NativeData
variable (d : NativeData)

def weakProjectionCost := (1+d.P) * (d.weakSourceCost + d.weakSlotCost)
def weakCurlCost := 16 * (2:ℝ)^d.N * normalClockSize d.t d.g d.N d.x
def weakWordCost := d.G₀ * (2*d.weakProjectionCost + d.P^2*d.weakCurlCost)
def totalLoadCost := (d.I.card : ℝ) * d.weakWordCost

theorem totalLoadCost_nonneg (h : d.Regular) : 0 ≤ d.totalLoadCost := by
  have hp := zero_le_one.trans h.physical.one
  have hg := (abs_nonneg _).trans h.lapse_le
  have hU := zero_le_one.trans h.low_one
  have hF := h.composition.force_nonneg
  have hO := h.composition.op_nonneg
  have hP₀ := (norm_nonneg _).trans (h.mask none)
  have hΓ : 0 ≤ d.Γ :=
    (norm_nonneg (jet [] (clockScalar (F := Grad Q →L[ℝ] Rows)
      (fun y => clockWeight (d.g y) (lowerClockSlope d.t d.g y) none)) d.x)).trans
        (h.branches none [] (by simp))
  have hB := (norm_nonneg _).trans (h.parameter_deriv none)
  have hK₂ := (norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv
  have hc := normalClockSize_nonneg d.t d.g d.N d.x
  unfold totalLoadCost weakWordCost weakProjectionCost weakCurlCost
    weakSourceCost weakSlotCost rowSourceCost
  positivity

theorem weak_projection_bound (h : d.Regular) (α : Word) (hα : α ∈ d.I) (i : Axis) :
    let b := c d.q d.p
    let X := Graph.diff (d.W α) d.p
    d.m ^ (power α + 3/10) * (Real.sqrt d.J *
      ‖b.ehat (lowerNativeRows b X) i‖) ≤ d.weakProjectionCost * d.S := by
  intro b X
  have he := sideProjection_native d.q d.e d.t d.d₀ d.g d.x α d.ε h.amp h.units
    h.time h.normal h.side h.clock h.valid h.inverse h.smooth h.state_smooth h.clock_smooth
    h.slope_smooth (h.word_diff α hα) h.normalized i
  let bN := (symbols d.e).coeff (d.zN d.x)
  change b.ehat (lowerNativeRows b X) i = sideProjection bN i (d.weakSource α - d.weakTime α) at he
  rw [he]
  have hV : ‖bN.V‖ ≤ d.P :=
    sideProjection_coefficient h.amp h.amp_le h.units h.normalized.self_of_nhds h.physical.V
  exact side_projection_residual bN i hV (Real.rpow_nonneg h.lower.le _)
    (d.weak_source_bound h α hα) (d.weak_slot_bound h α hα)

theorem weak_word_bound (h : d.Regular)
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x))
    (α : Word) (hα : α ∈ d.I) :
    totalLoad d.G (d.W α) d.p (d.g d.x) (d.u α) ≤
      d.weakWordCost * d.m ^ (-(3:ℝ)/10) * d.S := by
  let b := c d.q d.p
  let X := Graph.diff (d.W α) d.p
  have hc := entrance_side_curl_source d.q d.t d.d₀ d.g d.x α d.N d.m d.ε
    h.time h.normal h.side h.clock_smooth hgi h.inverse (h.clock.mono fun _ hy => hy.2.1)
    (h.clock.mono fun _ hy => hy.2.2.1) h.smooth h.lower h.amp.le h.min h.spacing (d.orders hα).2.2
  have hc' : d.m ^ (power α + 3/10) * curlSize d.J d.ε 0 (transverseCurlK X)
      (fun i j => (X (.y i)).w j - (X (.y j)).w i) ≤ d.weakCurlCost * d.S := by
    unfold weakCurlCost
    rw [mul_assoc _ (normalClockSize _ _ _ _)]
    exact hc
  have he := side_error_size b X h.physical.one h.amp.le h.amp_le h.spacing
    h.physical.C h.physical.V (Real.rpow_nonneg h.lower.le _) (d.weak_projection_bound h α hα) hc'
  exact total_load_shift d.G (d.W α) d.p (d.g d.x) h.lower h.lapse_le he

theorem totalLoad_sharp (h : d.Regular)
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x)) :
    (∑ α ∈ d.I, totalLoad d.G (d.W α) d.p (d.g d.x) (d.u α)) ≤
      d.totalLoadCost * d.m ^ (-(3:ℝ)/10) * d.S := by
  refine (Finset.sum_le_sum (fun α hα => d.weak_word_bound h hgi α hα)).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  unfold totalLoadCost
  ring

theorem totalLoad_bound (h : d.Regular)
    (hgi : DifferentiableAt ℝ d.g (clockChange d.t dt d.g d.x)) :
    (∑ α ∈ d.I, totalLoad d.G (d.W α) d.p (d.g d.x) (d.u α)) ≤
      d.totalLoadCost * spatialLoss d.m * d.S := by
  have hw : d.m ^ (-(3:ℝ)/10) ≤ spatialLoss d.m :=
    Real.rpow_le_rpow_of_exponent_ge h.lower (h.min.trans h.spacing) (by norm_num)
  exact (d.totalLoad_sharp h hgi).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw (d.totalLoadCost_nonneg h)) d.S_nonneg)

end NativeData
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
