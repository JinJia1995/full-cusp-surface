import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Cusp.LocalConstruction

/-- At high order the remainder is affine in the square root of the
energy. Pairing with one jet gives an affine bound in the energy itself. -/
theorem sqrt_energy_affine {a b d T : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ d) (hT : 0 ≤ T) :
    a*T + b*(1+Real.sqrt T)*Real.sqrt T ≤
      (a+2*b+d)*(1+T) := by
  have hs : 2*Real.sqrt T ≤ 1+T := by
    nlinarith only [sq_nonneg (Real.sqrt T-1), Real.sq_sqrt hT]
  have h' : (1+Real.sqrt T)*Real.sqrt T ≤ 2*(1+T) := by
    rw [add_mul,one_mul, ← pow_two, Real.sq_sqrt hT]
    linarith only [hs,hT]
  have hm := mul_le_mul_of_nonneg_left h' hb
  nlinarith only [hm, mul_nonneg hd (by linarith : 0 ≤ 1+T), ha]

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.sqrt_energy_affine
