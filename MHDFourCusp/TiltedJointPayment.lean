import MHDFourCusp.TiltedJointCore

/-!
# Keeping a positive part of every dissipation

Write Q for the normal gain and R for compression. The coefficient
part of the pressure equation has already used half of each gain.
The native rows and the transport background use one eighth each.
This leaves one quarter, half of which is available for
transfers from the top and companion equations.

The signed normal curl contribution of the top equation is -T.
Putting +T with the top work leaves the sum of both normal tests
on a single line. Only this sum needs a curl estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp
open StripNorm (topWords)
open Closing (combinedRate)
open LowerMaterial (spatialLoss)

variable (k : Cut)

def gains (m : ℝ) (x : Point) := k.normalGain m x + k.spacingGain m x

def retained (m c₀ : ℝ) (x : Point) := k.orderDamping m c₀ x / 2 + k.gains m x / 8

def otherWork (m v L₀ : ℝ) (x : Point) :=
  work (topWords Index k.N) k.highFlux m x - k.topCharge m v L₀ x +
    work (Hierarchy.positive k.N) k.auxFlux m x

def nativePaid (m ε c C₄ : ℝ) (x : Point) : Prop :=
  k.squareSum m (k.ordinary x) ≤
    (k.gains m x + c*k.g x*ε*(k.packed ε m x)^2)/8 +
    m ^ (-(4:ℝ)/5) * C₄ * (k.packed ε m x)^2

def transportPaid (m ε C₉ : ℝ) (x : Point) : Prop :=
  k.squareSum m (k.back x) ≤ k.gains m x / 8 +
    spatialLoss m * C₉ * (k.packed ε m x)^2

def curlPaid (m ε T D₄ : ℝ) (x : Point) : Prop :=
  -k.squareSum m (k.curl x) - T ≤ m ^ (-(4:ℝ)/5) * D₄ * (k.packed ε m x)^2

def otherPaid (m v L₀ c₀ ε T H₉ H₄ H₁ : ℝ) (x : Point) : Prop :=
  k.otherWork m v L₀ x + T ≤
    k.retained m c₀ x + combinedRate H₉ H₄ H₁ m * (k.packed ε m x)^2

private theorem collect {d R b w y N S z T μ θ χ C₉ C₄ D₄ J : ℝ}
    (h : d + N/2 + S/2 ≤ R + (z/2)*J^2)
    (hr : R = b+w-y)
    (hb : b ≤ (N+S)/8 + μ*C₉*J^2)
    (hw : w ≤ (N+S+z*J^2)/8 + θ*C₄*J^2)
    (hy : -y-T ≤ θ*D₄*J^2)
    (hz : 0 ≤ z) (hz' : z ≤ χ) :
    d + (N+S)/4 - T ≤ (C₉*μ + (C₄+D₄)*θ + χ)*J^2 := by
  linarith only [h,hr,hb,hw,hy,mul_le_mul_of_nonneg_right hz' (sq_nonneg J),
    mul_nonneg hz (sq_nonneg J)]

private theorem finish {d D W O R e q T A H : ℝ}
    (h : d + D ≤ W + O) (hW : W + R/4 - T ≤ A)
    (hO : O + T ≤ e + H) (he : e = D/2 + R/8) (hq : q = A+H) :
    d + e ≤ q := by linarith only [h,hW,hO,he,hq]

variable {k} {x : Point} {m ε M L c P A B K C : ℝ}
variable {T v L₀ c₀ C₉ C₄ D₄ H₉ H₄ H₁ : ℝ}

namespace Core
variable (h : k.Core x m ε M L c P A B K C)
include h

theorem retained_nonneg (hc : 0 < c₀) : 0 ≤ k.retained m c₀ x :=
  add_nonneg (div_nonneg (h.point.order_nonneg h.transport.weight hc) (by norm_num))
    (div_nonneg (add_nonneg h.gains.1 h.gains.2) (by norm_num))

theorem lower_and_curl (hlaw : k.Law x)
    (hb : k.transportPaid m ε C₉ x) (hw : k.nativePaid m ε c C₄ x)
    (hy : k.curlPaid m ε T D₄ x) :
    work (Hierarchy.lower k.N) k.lowFlux m x + k.gains m x / 4 - T ≤
      combinedRate C₉ (C₄+D₄) (c*B) m * (k.packed ε m x)^2 := by
  obtain ⟨_,_,_,_,_,_,hp,_⟩ := h.parameters
  let d := h.transport
  have hg := (le_abs_self _).trans d.bound.lapse
  have hz := mul_pos hp.compression h.positive
  have hv : 1 ≤ m ^ (-(1:ℝ)/2) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    d.weight (d.spacing.trans d.upper) (by norm_num)
  have hχ : c*k.g x*ε ≤ c*B*m^(-(1:ℝ)/2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hg hp.compression.le)
      (d.small.trans hv) d.positive.le (mul_nonneg hp.compression.le d.bound.nonneg)
  exact collect (h.signed_lower hlaw) (k.remaining_eq x m) hb hw hy
    (mul_pos hz d.positive).le hχ

theorem signed (hlaw : k.Law x) (hc : 0 < c₀) (hv : c₀ ≤ -v)
    (hL : 0 ≤ L₀) (hN : Large k.N L₀ c₀)
    (hb : k.transportPaid m ε C₉ x) (hw : k.nativePaid m ε c C₄ x)
    (hy : k.curlPaid m ε T D₄ x) (ho : k.otherPaid m v L₀ c₀ ε T H₉ H₄ H₁ x) :
    k.bulk m v x + k.retained m c₀ x ≤
      combinedRate (C₉+H₉) (C₄+D₄+H₄) (c*B+H₁) m * (k.packed ε m x)^2 := by
  have ht := h.point.signed_orders h.transport.weight hc hv hL hN
  unfold residualWork at ht
  rw [add_assoc] at ht
  unfold otherPaid at ho
  refine finish ht (h.lower_and_curl hlaw hb hw hy) ho rfl ?_
  unfold combinedRate
  ring

end Core
end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Core.signed
