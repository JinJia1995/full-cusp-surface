import MHDFourCusp.TiltedJointSide
import MHDFourCusp.TiltedRowWork
import MHDFourCusp.TiltedMaterialLoad

/-!
# One set of constants for the native and transverse pressure rows

The chart, word cutoff, multiplier and point belong to the cut.
The remaining row data below can be fixed on a whole positive prefix.
The new terms are estimated before summing the current. No row-error
inequality is among the assumptions.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open PressureRows (Eigen)
open LowerMaterial
open Recovery.Product
open Closing (combinedRate)
open scoped ContDiff

structure RowBounds where
  e : Eigen
  region : Set Q
  low : ℝ
  force : ℝ
  op : ℝ
  lapse : ℝ
  mask : ℝ
  branch : ℝ
  derivative : ℝ
  spacing : ℝ
  unit : ℝ
  unitD : ℝ
  tiltedD : ℝ

variable (k : Cut) (b : RowBounds)

def row (x : Point) (m ε M L P A : ℝ) : NativeData :=
  ⟨k.q,b.e,k.t,k.d₀,k.g,k.cut,k.ν,x,k.N,m,ε,b.region,M,L,P,b.low,b.force,b.op,
    b.lapse,A,b.mask,b.branch,b.derivative,b.spacing,b.unit,b.unitD,b.tiltedD⟩

def sourceCost := rowSourceCost (k.N-1) b.low b.force b.op b.mask b.branch b.tiltedD b.derivative

def coefficientBudget (M L P : ℝ) :=
  PressureEnergy.Fields.nativeRowCost (Hierarchy.lower k.N)
    ((1+2*P) * k.sourceCost b * lowerWordCost M L)

def spacingCost (P A : ℝ) :=
  let W := timeSlotCost P b.tiltedD b.unit b.unitD b.derivative b.spacing
  (Hierarchy.lower k.N).card * (8*A * curlColumnCost P * (b.lapse*P*(k.N*W)))

def transverseCost (P Γ : ℝ) :=
  let Z := (1+P) * (k.sourceCost b + (k.N:ℝ)*(b.tiltedD*b.derivative))
  (Hierarchy.lower k.N).card * (b.lapse * (2*Z + P^2 * (16 * (2:ℝ)^k.N * Γ)))

variable {k b} {x : Point} {m ε M L c P A B K C H R D Γ : ℝ}

theorem transverse_le (hd : (k.row b x m ε M L P A).Regular)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ) :
    (k.row b x m ε M L P A).totalLoadCost ≤ k.transverseCost b P Γ := by
  let d := k.row b x m ε M L P A
  have hb : 0 ≤ b.lapse := (abs_nonneg _).trans hd.lapse_le
  change (d.I.card : ℝ) * (b.lapse * (2*d.weakProjectionCost +
    P^2 * (16 * (2:ℝ)^k.N * normalClockSize k.t k.g k.N x))) ≤
    (d.I.card : ℝ) * (b.lapse * (2*d.weakProjectionCost + P^2 * (16 * (2:ℝ)^k.N * Γ)))
  gcongr

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem native (hd : (k.row b x m ε M L P A).Regular)
    (hC : k.coefficientBudget b M L P ≤ C) :
    k.nativePaid m ε c (k.spacingCost b P A) x := by
  let d := k.row b x m ε M L P A
  obtain ⟨_,_,_,_,_,_,hp,hν,hcut,hx⟩ := h.parameters
  have hrow := d.native_eighth hd h.falls hν hcut hx hC hp
  have hsum : k.squareSum m (k.ordinary x) ≤ d.total :=
    Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)
  refine (hsum.trans hrow).trans_eq ?_
  change _ = (d.g d.x * d.f.m' d.p * d.Q₀ + d.r*d.V + c*d.g d.x*d.ε*d.S^2)/8 +
    d.m ^ (-(4:ℝ)/5)*d.errorCost*d.S^2
  rw [neg_div]
  ring

theorem transverse (hd : (k.row b x m ε M L P A).Regular)
    (hg : k.Germs x) (hΓ : normalClockSize k.t k.g k.N x ≤ Γ) :
    k.loads m x ≤ k.transverseCost b P Γ * spatialLoss m * k.packed ε m x := by
  let d := k.row b x m ε M L P A
  have hv := zero_le_one.trans (spatialLoss_one hd.lower (hd.min.trans hd.spacing))
  exact (d.totalLoad_bound hd (hg.image.differentiableAt (by simp))).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (transverse_le hd hΓ) hv) d.S_nonneg)

theorem actual_rows (hd : (k.row b x m ε M L P A).Regular)
    (hg : k.Germs x) (hN : 0 < k.N) (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (a : k.BackgroundData x ε c M L A P H R D)
    (hC : k.coefficientBudget b M L P ≤ C) :
    work (Hierarchy.lower k.N) k.lowFlux m x + k.gains m x / 4 - k.topNormal m x ≤
      combinedRate (k.backgroundCost A P B K H ε (k.transverseCost b P Γ))
        (k.spacingCost b P A+k.curlCost P A B Γ ε) (c*B) m * (k.packed ε m x)^2 :=
  h.pressure hg hN hΓ a (h.transverse hd hg hΓ) (h.native hd hC)

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.actual_rows
