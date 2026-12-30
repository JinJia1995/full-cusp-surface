import MHDFourCusp.TiltedJointBalance
import MHDFourCusp.PressureTopWeight

/-!
# The signed rate and the available damping

The top time multiplicity is charged in the corrected time density.
The lower and geometric weighting terms are left in their own
densities. This also treats words with zero weight exponent, for
which the only available lower damping comes from the actual equation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp
open PressureEnergy (Flux totalDiv)
open Recovery.Product (power power_nonneg)
open StripNorm (topWords topPower)

def work (I : Finset Word) (F : Word → Flux) (r : ℝ) (x : Point) :=
  ∑ α ∈ I, r ^ (2*power α) * totalDiv (F α) x

def damping (I : Finset Word) (F : Word → Flux) (r c₀ : ℝ) (x : Point) :=
  ∑ α ∈ I, 2 * power α * (c₀ / r) * (r ^ (2*power α) * F α .t x)

theorem damping_nonneg (I : Finset Word) (F : Word → Flux) {r c₀ : ℝ} {x : Point}
    (hr : 0 ≤ r) (hc : 0 ≤ c₀) (hF : ∀ α ∈ I, 0 ≤ F α .t x) :
    0 ≤ damping I F r c₀ x :=
  Finset.sum_nonneg fun α hα => mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (power_nonneg α)) (div_nonneg hc hr))
    (mul_nonneg (Real.rpow_nonneg hr _) (hF α hα))

theorem signed_add (I : Finset Word) (F : Word → Flux) {r v c₀ : ℝ} {x : Point}
    (hr : 0 < r) (hv : c₀ ≤ -v) (hF : ∀ α ∈ I, 0 ≤ F α .t x) :
    signed I F r v x + damping I F r c₀ x ≤ work I F r x := by
  unfold signed damping work
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro α hα
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hv hr.le)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (power_nonneg α)))
    (mul_nonneg (Real.rpow_nonneg hr.le (2*power α)) (hF α hα))
  linarith only [h]

namespace Cut
variable (k : Cut)

def topCharge (r v L : ℝ) (x : Point) :=
  ∑ α ∈ topWords Index k.N,
    (2 * (1+1/20) * count α * (-v/r) + L/r) *
      (r ^ (2*power α) * k.highFlux α .t x)

def topDamping (r c₀ : ℝ) (x : Point) :=
  (2*c₀/r) * ∑ α ∈ topWords Index k.N, r ^ (2*power α) * k.highFlux α .t x

def orderDamping (r c₀ : ℝ) (x : Point) :=
  damping (Hierarchy.lower k.N) k.lowFlux r c₀ x +
    k.topDamping r c₀ x + damping (Hierarchy.positive k.N) k.auxFlux r c₀ x

def residualWork (r v L : ℝ) (x : Point) :=
  work (Hierarchy.lower k.N) k.lowFlux r x +
    (work (topWords Index k.N) k.highFlux r x - k.topCharge r v L x) +
    work (Hierarchy.positive k.N) k.auxFlux r x

variable {k} {r v L c₀ ε M H : ℝ} {x : Point}

theorem top_coefficient {α : Word} (hα : α ∈ topWords Index k.N)
    (hr : 0 < r) (hc : 0 < c₀) (hv : c₀ ≤ -v)
    (hL : 0 ≤ L) (hN : Large k.N L c₀) :
    2 * (1+1/20) * count α * (-v/r) + L/r + 2*c₀/r ≤
      2 * power α * (-v/r) := by
  have hβ : power α = topPower 3 k.N none α := by
    unfold power StripNorm.lowPower topPower
    rw [StripNorm.mem_topWords.mp hα]
  have hN' := mul_le_mul_of_nonneg_right (hN.2 α hα).le
    (div_nonneg (hc.le.trans hv) hr.le)
  have h₁ := Differentiation.local_rate hr hc hL hv
  have h₂ := div_le_div_of_nonneg_right hv hr.le
  rw [hβ, show 2*c₀/r = 2*(c₀/r) by ring]
  linarith only [hN',h₁,h₂]

namespace AtPoint
variable (h : k.AtPoint ε M H x)
include h

theorem order_nonneg (hr : 0 < r) (hc : 0 < c₀) : 0 ≤ k.orderDamping r c₀ x :=
  add_nonneg (add_nonneg (damping_nonneg _ _ hr.le hc.le fun α _ => h.lower_nonneg α)
    (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hc.le) hr.le)
      (Finset.sum_nonneg fun α _ =>
        mul_nonneg (Real.rpow_nonneg hr.le _) (h.top_nonneg α))))
    (damping_nonneg _ _ hr.le hc.le fun α _ => h.companion_nonneg α)

theorem top_signed (hr : 0 < r) (hc : 0 < c₀) (hv : c₀ ≤ -v)
    (hL : 0 ≤ L) (hN : Large k.N L c₀) :
    signed (topWords Index k.N) k.highFlux r v x + k.topDamping r c₀ x ≤
      work (topWords Index k.N) k.highFlux r x - k.topCharge r v L x := by
  unfold signed topDamping work topCharge
  rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro α hα
  have h₁ := mul_le_mul_of_nonneg_right (top_coefficient (k := k) hα hr hc hv hL hN)
    (mul_nonneg (Real.rpow_nonneg hr.le (2*power α)) (h.top_nonneg α))
  linarith only [h₁]

theorem signed_orders (hr : 0 < r) (hc : 0 < c₀) (hv : c₀ ≤ -v)
    (hL : 0 ≤ L) (hN : Large k.N L c₀) :
    k.bulk r v x + k.orderDamping r c₀ x ≤ k.residualWork r v L x := by
  unfold bulk orderDamping
  rw [add_add_add_comm, add_add_add_comm (signed (Hierarchy.lower k.N) k.lowFlux r v x)]
  exact add_le_add (add_le_add
    (signed_add _ _ hr hv fun α _ => h.lower_nonneg α) (h.top_signed hr hc hv hL hN))
    (signed_add _ _ hr hv fun α _ => h.companion_nonneg α)

end AtPoint
end Cut
end MHDFourCusp.MHD.PressureWord.Top.Joint
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.AtPoint.signed_orders
