import MHDFourCusp.TiltedJointPrefix
import MHDFourCusp.TiltedCurlPaidTotal

/-!
# The two normal tests at a single spacetime point

The same word column is used in the initial change of variables,
the normal curl calculation and the work in the energy identity.
This fixes the sign of the term which must be added to the top work.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Filter Topology
open PressureEnergy (Graph)
open PressureRows (clockChange D db)
open Divergence (dt)
open StripNorm (topWords topPower)
open Recovery.Product
open LowerMaterial
open scoped ContDiff

variable (k : Cut)

structure Germs (k : Cut) (x : Point) : Prop where
  smooth : Smooth k.q (k.F x)
  lapse : ContDiffAt ℝ ∞ k.g x
  image : ContDiffAt ℝ ∞ k.g (clockChange k.t dt k.g x)
  time : ∀ᶠ y in 𝓝 x, D dt k.g y = 0
  normal : ∀ᶠ y in 𝓝 x, D db k.g y = 0

def topNormal (m : ℝ) (x : Point) :=
  ∑ α ∈ topWords Index k.N, m ^ (2*topPower 3 k.N none α) *
    topNormalRow k.q (k.W α) (k.F x) (k.g x)

def topSide (m : ℝ) (x : Point) :=
  ∑ α ∈ topWords Index k.N, m ^ (2*topPower 3 k.N none α) *
    topSideCurlRow k.q (k.W α) (k.F x) (k.g x)

def curlCost (P A B Γ ε : ℝ) := B * ε * Γ * normalCurlFactor k.N P A

theorem top_curl (m : ℝ) (x : Point) :
    (∑ α ∈ topWords Index k.N, m ^ (2*topPower 3 k.N none α) *
      entranceCurlWork k.q k.t k.d₀ k.g α x) + k.topNormal m x = k.topSide m x := by
  unfold topNormal topSide
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← mul_add, top_curl_split]
  exact congrArg (_ * ·) (sub_add_cancel _ _)

theorem curls_le {m : ℝ} (hm : 0 ≤ m) (x : Point) :
    -k.squareSum m (k.curl x) - k.topNormal m x ≤
      normalCurlTotal k.q k.t k.d₀ k.g k.cut k.ν k.N m x := by
  rw [sub_eq_add_neg]
  unfold squareSum topNormal normalCurlTotal
  rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
  refine add_le_add (Finset.sum_le_sum fun α _ => ?_) (Finset.sum_le_sum fun α _ => ?_)
  · rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)
  · rw [← mul_neg]
    exact mul_le_mul_of_nonneg_left (neg_le_abs _) (Real.rpow_nonneg hm _)

variable {k} {x : Point} {m ε M L c P A B K C Γ : ℝ}

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem column (hg : k.Germs x) (α : Word) : Graph.ColumnC1 (k.W α) (k.F x) :=
  entranceWordColumn_C1 k.q k.t k.d₀ k.g α x h.transport.tm h.positive.ne'
    h.transport.inv.self_of_nhds.2 hg.lapse hg.image hg.smooth

theorem normal_curl (hg : k.Germs x) (hN : 0 < k.N)
    (hΓ : normalClockSize k.t k.g k.N x ≤ Γ) :
    k.curlPaid m ε (k.topNormal m x) (k.curlCost P A B Γ ε) x := by
  let d := h.transport
  have hnorm := (normal_curl_total k.q k.t k.d₀ k.g k.cut k.ν x k.N m ε P A hN
    d.tm d.nm d.tr hg.lapse (hg.image.differentiableAt (by simp)) d.inv hg.time hg.normal
    hg.smooth d.weight d.positive.le d.small d.spacing d.upper d.coeff h.speed d.slope
    h.point.multiplier d.metric).2.1
  have hp := zero_le_one.trans d.coeff.one
  have ha := (norm_nonneg (k.G.fields.A (k.F x))).trans d.metric
  have hn := normalCurlFactor_nonneg k.N hp ha
  have hγ := normalClockSize_nonneg k.t k.g k.N x
  have hε := d.positive.le
  have hcoeff : |k.g x| * ε * normalClockSize k.t k.g k.N x * normalCurlFactor k.N P A ≤
      k.curlCost P A B Γ ε :=
    mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right d.bound.lapse hε)
      hΓ hγ (mul_nonneg d.bound.nonneg hε)) hn
  refine ((k.curls_le d.weight.le x).trans hnorm).trans ?_
  rw [neg_div, mul_assoc (m ^ (-(4/5:ℝ)))]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) (Real.rpow_nonneg d.weight.le _)

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.normal_curl
