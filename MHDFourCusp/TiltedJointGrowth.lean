import MHDFourCusp.TiltedJointAmplification
import MHDFourCusp.TiltedJointPrefix

/-!
# Size of the amplification on the entrance interval

We use the initial minimum only. No negative power of the terminal
minimum occurs. The three gains are kept separate because their
coefficients can have different dependence on the amplitude.
-/
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint
open Cusp Set
open PressureEnergy (Box)
open Closing (combinedPotential)

variable {ε κ R G G₉ G₄ G₁ s r : ℝ}

namespace Cut
variable {k : Cut} {b : Box} {m : ℝ → ℝ} {M L Λ : ℝ}

theorem bound_twice (he : 0 < ε) (hk : 0 < κ) (hR : 0 ≤ R)
    (h₉ : 0 ≤ cost M L*G₉) (h₄ : 0 ≤ cost M L*G₄) (h₁ : 0 ≤ cost M L*G₁)
    (hr : 0 ≤ m b.start) (hr₁ : m b.start ≤ R * ε^50)
    (hs : exponentBound κ R ε (cost M L*G₉) (cost M L*G₄) (cost M L*G₁) ≤ Real.log 2)
    (hE : 0 ≤ k.energy b m b.start) (hΛ : 0 ≤ Λ) (ht : b.start ≤ s) :
    k.bound b m (κ*ε) M L G₉ G₄ G₁ Λ s ≤ 2*(k.energy b m b.start + Λ*(s-b.start)) := by
  have h := Real.exp_le_exp.mpr ((exponent_bound he hk hR h₉ h₄ h₁ hr hr₁).trans hs)
  rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at h
  exact mul_le_mul_of_nonneg_right h (add_nonneg hE (mul_nonneg hΛ (sub_nonneg.mpr ht)))

end Cut
end MHDFourCusp.MHD.PressureWord.Top.Joint
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.small_exponent
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.bound_twice
