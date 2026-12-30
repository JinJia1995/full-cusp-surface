import MHDFourCusp.TiltedRowTopData

/-!
# A uniform cost for the frozen output

The normalized frozen map is bounded by the same compact test
constant on both the full row and its three fine entries. This
lets us replace every subcritical spacing exponent by 4/5 after
testing, without weakening the leading endpoint.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

def TopBasis.common (b : TopBasis) :=
  6*b.A * (Real.sqrt (b.L*StripNorm.testedCost b.M b.L) *
    (b.G*nativeEndpointTestCost b.M))

def fineFactor :=
  6*d.A₀ * (d.testSize * (d.G₀*‖fineTestMap d.normalizedCoeff‖))

def blockFactor :=
  6*d.A₀ * (d.testSize * (d.G₀*‖frozenFineCLM d.normalizedCoeff‖))

theorem fine_factor (h : d.Regular) : 0 ≤ d.fineFactor ∧ d.fineFactor ≤ d.basis.common := by
  have hA : 0 ≤ d.A₀ := (norm_nonneg (d.f.A d.p)).trans h.metric
  have hG := (abs_nonneg _).trans h.lapse_le
  have hs : 0 ≤ d.testSize := Real.sqrt_nonneg _
  have hf := d.top_map h
  change 0 ≤ d.fineFactor ∧ d.fineFactor ≤
    6*d.A₀ * (d.testSize * (d.G₀*nativeEndpointTestCost d.M))
  unfold fineFactor
  exact ⟨by positivity, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hG) hs) (by positivity)⟩

theorem block_factor (h : d.Regular) : 0 ≤ d.blockFactor ∧ d.blockFactor ≤ d.basis.common := by
  have hA : 0 ≤ d.A₀ := (norm_nonneg (d.f.A d.p)).trans h.metric
  have hG := (abs_nonneg _).trans h.lapse_le
  have hs : 0 ≤ d.testSize := Real.sqrt_nonneg _
  have hf := d.top_frozen h
  change 0 ≤ d.blockFactor ∧ d.blockFactor ≤
    6*d.A₀ * (d.testSize * (d.G₀*nativeEndpointTestCost d.M))
  unfold blockFactor
  exact ⟨by positivity, mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf hG) hs) (by positivity)⟩

theorem common_nonneg (h : d.Regular) : 0 ≤ d.basis.common :=
  (d.fine_factor h).1.trans (d.fine_factor h).2

theorem fee_le (h : d.Regular) {C D : ℝ} (hCD : C ≤ D) : d.fee C ≤ d.fee D :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCD
    (Real.rpow_nonneg h.lower.le _)) (sq_nonneg _)

theorem charge (h : d.Regular) {s X Y Z : ℝ} (hs : -(4/5:ℝ) ≤ s)
    (hx : 0 ≤ X ∧ X ≤ d.basis.common) (hy : 0 ≤ Y) (hz : Y ≤ Z) :
    d.m^s * (X*Y) * d.S^2 ≤ d.fee (d.basis.common*Z) :=
  (d.fee_pow h hs (mul_nonneg hx.1 hy)).trans
    (d.fee_le h (mul_le_mul hx.2 hz hy (hx.1.trans hx.2)))

theorem charge_zero (h : d.Regular) {X Y Z : ℝ}
    (hx : 0 ≤ X ∧ X ≤ d.basis.common) (hy : 0 ≤ Y) (hz : Y ≤ Z) :
    X*Y*d.S^2 ≤ d.fee (d.basis.common*Z) := by
  simpa only [Real.rpow_zero,one_mul] using d.charge h (s := 0) (by norm_num) hx hy hz

theorem fee_abs (h : d.Regular) (C : ℝ) : d.fee C ≤ d.fee |C| :=
  d.fee_le h (le_abs_self _)

theorem central_weight {α : Word} (h : 23 ≤ d.N) (ha : α.length = d.N) :
    0 < α.length ∧ 1 ≤ power α :=
  ⟨by omega, top_power (α := α) (by omega)⟩

/-- A common bound applies to every point of the same fixed family.
The fields of b are chosen independently of the order, whereas the
fields of n and the derivative bound T may depend on it. -/
def UniformFee (b : TopBasis) (n : TopOrder) (D T C : ℝ)
    (Y : NativeData → Word → TestBlock) : Prop :=
  ∀ (d : NativeData), d.basis = b → d.order = n → d.TopRegular D T →
    ∀ α : Word, α.length = d.N → d.topAbs α (Y d α) ≤ d.fee C

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.charge
