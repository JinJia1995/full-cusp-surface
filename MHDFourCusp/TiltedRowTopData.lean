import MHDFourCusp.TiltedRowTopSplit
import MHDFourCusp.EntranceTimeSlope
import MHDFourCusp.EntranceEndpointNativePaid
import MHDFourCusp.RecoveryBounds

/-!
# Uniform parameters of the top state estimate

The coefficient of the unweighted top state square is fixed before
the order. The order, low derivative budget and clock derivatives
may enter the integrable term. All quantities in this file are in
the physical pressure units of the divergence identity.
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

structure TopBasis where
  e : Eigen
  K : Set Q
  M : ℝ
  L : ℝ
  G : ℝ
  A : ℝ

structure TopOrder where
  N : ℕ
  U : ℝ
  B : ℝ
  H : ℝ

def basis : TopBasis := ⟨d.e,d.K,d.M,d.L,d.G₀,d.A₀⟩
def order : TopOrder := ⟨d.N,d.U,d.B,d.H₁⟩

def normalizedCoeff := (symbols d.e).coeff (d.zN d.x)
def testSize := Real.sqrt (d.L * StripNorm.testedCost d.M d.L)
def topWeight (α : Word) := d.m ^ (2*power α)
def topAbs (α : Word) (Y : TestBlock) := d.topWeight α * |d.topPair α Y|
def fee (C : ℝ) := d.m ^ (-(4/5:ℝ)) * C * d.S^2

structure TopRegular (D T : ℝ) : Prop where
  regular : d.Regular
  lapse : 1/2 ≤ d.g d.x
  fixed_low : SmallCoefficient.Low d.q d.p d.ε D
  gap : Nonempty (Normal.Gap (c d.q d.p))
  inverse : ‖Recovery.solve d.normalizedCoeff‖ ≤ T
  positive : 0 ≤ T
  branches : ∀ (ν : ClockBranch) (β : Word), β.length ≤ d.N →
    ‖jet β (clockScalar (F := Grad Q →L[ℝ] Rows)
      (fun y => clockWeight (d.g y) (lowerClockSlope d.t d.g y) ν)) d.x‖ ≤ T
  central : ‖step none (operator d.e ∘ d.zN) d.x‖ ≤ T
  slope : ‖slopeOp d.e (d.θ d.x)‖ ≤ T
  slope_step : ‖fderiv ℝ (slopeOp d.e) (d.θ d.x)‖ ≤ T
  intercept_step : ‖fderiv ℝ (interceptOp d.e) (d.θ d.x)‖ ≤ T

theorem top_power {α : Word} (h : 23 ≤ α.length) : 1 ≤ power α := by
  have h' : (23:ℝ) ≤ α.length := by exact_mod_cast h
  linarith only [degree_lo α,degree_weight α,h']

theorem form_top (h : d.Regular) (y z : State) :
    |A d.q d.p y z| ≤ d.A₀ * (‖y‖*‖z‖) := by
  rw [← Real.norm_eq_abs]
  exact ((A d.q d.p y).le_opNorm z).trans
    ((mul_le_mul_of_nonneg_right (((A d.q d.p).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right h.metric (norm_nonneg _))) (norm_nonneg _)).trans_eq
        (mul_assoc _ _ _))

theorem top_frozen (h : d.Regular) :
    ‖frozenFineCLM d.normalizedCoeff‖ ≤ nativeEndpointTestCost d.M := by
  obtain ⟨δ,_,hh⟩ := h.test.estimates
  exact native_endpoint_test_cost _ (hh _ h.center (h.lower.le.trans h.min) h.spacing).1

theorem top_map (h : d.Regular) :
    ‖fineTestMap d.normalizedCoeff‖ ≤ nativeEndpointTestCost d.M := by
  refine ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg _).trans (d.top_frozen h)) fun r => ?_
  have hf : ‖fine r‖ ≤ ‖r‖ := (norm_fst_le r.2).trans (norm_snd_le r)
  exact ((frozenFineCLM d.normalizedCoeff).le_opNorm (fine r)).trans
    (mul_le_mul (d.top_frozen h) hf (norm_nonneg _) ((norm_nonneg _).trans (d.top_frozen h)))

theorem topState_nonneg (h : d.Regular) (α : Word) : 0 ≤ d.topState α :=
  add_nonneg (ConeSpeed.metric_nonneg h.smooth.valid.ambient _)
    (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg h.smooth.valid.ambient _)

theorem topWeight_nonneg (h : d.Regular) (α : Word) : 0 ≤ d.topWeight α :=
  Real.rpow_nonneg h.lower.le _

theorem fee_nonneg (h : d.Regular) {C : ℝ} (hc : 0 ≤ C) : 0 ≤ d.fee C :=
  mul_nonneg (mul_nonneg (Real.rpow_nonneg h.lower.le _) hc) (sq_nonneg _)

theorem fee_add (C D : ℝ) : d.fee C + d.fee D = d.fee (C+D) := by
  unfold fee
  ring

theorem fee_pow (h : d.Regular) {s C : ℝ} (hs : -(4/5:ℝ) ≤ s) (hc : 0 ≤ C) :
    d.m ^ s * C * d.S^2 ≤ d.fee C :=
  mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge h.lower
      (h.min.trans h.spacing) hs) hc) (sq_nonneg _)

theorem fee_const (h : d.Regular) {C : ℝ} (hc : 0 ≤ C) :
    C * d.S^2 ≤ d.fee C := by
  simpa only [Real.rpow_zero,one_mul] using d.fee_pow h (s := 0) (by norm_num) hc

theorem fee_sum {ι : Type} {I : Finset ι} (f : ι → ℝ) (h : d.Regular)
    {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i ∈ I, f i ≤ d.fee C) {n : ℕ}
    (hn : I.card ≤ n) : (∑ i ∈ I, f i) ≤ d.fee (n*C) := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (show (I.card:ℝ) ≤ n by exact_mod_cast hn)
    (d.fee_nonneg h hc)).trans_eq ?_
  unfold fee
  ring

theorem count_top {α : Word} (hn : α.length = d.N) (i : Index) :
    (α.count i : ℝ) ≤ d.N := by
  exact_mod_cast (List.count_le_length (a := i) (l := α)).trans hn.le

theorem abs_pair_sum (h : d.Regular) (α : Word) {ι : Type} (I : Finset ι)
    (v : ι → TestBlock) :
    d.topAbs α (∑ i ∈ I, v i) ≤ ∑ i ∈ I, d.topAbs α (v i) := by
  simp only [topAbs,map_sum,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (d.topWeight_nonneg h α)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_map
