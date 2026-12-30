import MHDFourCusp.TiltedJointEquation
import MHDFourCusp.TiltedCurlPaidSideEstimate

/-!
# Removing the full curl from the corrected top current

The transverse terms in Z and in B are tested in their own physical
units. Their sum requires the same integrable exponent as the normal
term. The large top coefficient is applied only to the time density
of this current.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open StripNorm (topWords topPower)
open LowerMaterial
open Closing (combinedRate)

variable (k : Cut)

def sideCost (P A B Γ : ℝ) :=
  (topWords Index k.N).card * sideCurlCost k.N P A B Γ

def topCurl (m : ℝ) (x : Point) :=
  ∑ α ∈ topWords Index k.N, m ^ (2*topPower 3 k.N none α) *
    entranceCurlWork k.q k.t k.d₀ k.g α x

def ordinaryTop (m v L₀ : ℝ) (x : Point) :=
  work (topWords Index k.N) k.highFlux m x - k.topCharge m v L₀ x - k.topCurl m x

variable {k} {x : Point} {m ε M L c P A B K C Γ v L₀ c₀ H₉ H₄ H₁ : ℝ}

theorem ordinary_identity (k : Cut) (m v L₀ : ℝ) (x : Point) :
    k.otherWork m v L₀ x + k.topNormal m x =
      (k.ordinaryTop m v L₀ x + work (Hierarchy.positive k.N) k.auxFlux m x) +
        k.topSide m x := by
  have h : k.topCurl m x + k.topNormal m x = k.topSide m x := k.top_curl m x
  rw [← h,ordinaryTop,otherWork]
  abel

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem side (hg : k.Germs x) (hΓ : normalClockSize k.t k.g k.N x ≤ Γ) :
    k.topSide m x ≤ k.sideCost P A B Γ * m ^ (-(4:ℝ)/5) * (k.packed ε m x)^2 := by
  let d := h.transport
  have hc := (top_side_curl_total k.q k.t k.d₀ k.g x k.N m ε P A d.tm d.nm d.tr hg.lapse
    (hg.image.differentiableAt (by simp)) d.inv hg.time hg.normal hg.smooth d.weight
    d.positive.le d.small d.spacing d.upper d.coeff d.metric).1
  have hp := zero_le_one.trans d.coeff.one
  have ha := (norm_nonneg (k.G.fields.A (k.F x))).trans d.metric
  have hγ := normalClockSize_nonneg k.t k.g k.N x
  have hB := d.bound.nonneg
  have hb : |k.g x| ≤ B := d.bound.lapse
  have hC : sideCurlCost k.N P A (k.g x) (normalClockSize k.t k.g k.N x) ≤
      sideCurlCost k.N P A B Γ := by
    unfold sideCurlCost
    rw [abs_of_nonneg hB]
    gcongr
  rw [neg_div]
  refine le_trans ?_ (hc.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _))
      (Real.rpow_nonneg d.weight.le _)) (sq_nonneg _)))
  exact Finset.sum_le_sum fun α _ => mul_le_mul_of_nonneg_left (le_abs_self _)
    (Real.rpow_nonneg d.weight.le _)

theorem remaining_top (hg : k.Germs x) (hΓ : normalClockSize k.t k.g k.N x ≤ Γ)
    (hh : k.ordinaryTop m v L₀ x + work (Hierarchy.positive k.N) k.auxFlux m x ≤
      k.retained m c₀ x + combinedRate H₉ H₄ H₁ m * (k.packed ε m x)^2) :
    k.otherPaid m v L₀ c₀ ε (k.topNormal m x) H₉ (H₄+k.sideCost P A B Γ) H₁ x := by
  unfold otherPaid
  rw [ordinary_identity]
  refine (add_le_add hh (h.side hg hΓ)).trans_eq ?_
  unfold combinedRate
  ring

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.remaining_top
