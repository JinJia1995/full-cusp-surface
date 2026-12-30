import MHDFourCusp.FieldRemoteCrossing
import MHDFourCusp.FieldRemoteShape
import MHDFourCusp.FieldNormalized

/-!
# An exact quadratic formula for the remote contribution to the time difference
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

namespace Remote
open Bump (ψ q)

variable {θ : ℝ}

def base := ell * (sigma ψ q b₀ / commonTime ψ q)

def gain := Z b₀ .rightFast .leftFast .rightSlow * width * energy / (2*fast b₀*Bump.m)

def signal (θ : ℝ) := base + gain * θ^2

theorem reduced_fast (θ : ℝ) :
    reduced (profile θ) point b₀ .rightFast =
      ell * reduced ψ q b₀ .rightFast + gain * θ^2 := by
  rw [reduced,reduced,amplitude,(values θ).1,fast_sum,increment,gain,
    show strength ψ q = Bump.m from rfl]
  ring

theorem reduced_slow (θ : ℝ) :
    reduced (profile θ) point b₀ .rightSlow = ell * reduced ψ q b₀ .rightSlow := by
  rw [reduced,reduced,amplitude,(values θ).1,slow_sum,
    show strength ψ q = Bump.m from rfl]
  ring

theorem shift (h : θ ∈ Icc (0:ℝ) (1/2)) :
    sigma (profile θ) point b₀ = commonTime ψ q * signal θ := by
  rw [(shape h).sigma_eq,leading,reduced_fast,reduced_slow,signal,base,
    bump.sigma_eq,mul_div_cancel_left₀ _ bump.time_positive.ne']
  ring

theorem shift_eq (h : θ ∈ Icc (0:ℝ) (1/2)) :
    sigma (profile θ) point b₀ / commonTime ψ q =
      ell * (sigma ψ q b₀ / commonTime ψ q) +
      Z b₀ .rightFast .leftFast .rightSlow * θ^2 * width * energy / (2*fast b₀*Bump.m) := by
  rw [shift h,mul_div_cancel_left₀ _ bump.time_positive.ne',signal,base,gain]
  ring

theorem magnitude : ψ q < 1/10 ∧ Bump.m < 1 := by
  have e := qBox.bump.bounds bump_evaluation.1
  have g := qBox.slopeBox.bounds bump_evaluation.2
  norm_num [grid] at e g
  change _ ∧ heightSlope q < 1
  constructor <;> linarith only [e,g]

theorem base_range : -1217/100000000 < base ∧ base < 0 := by
  have hv := bump.height bump_nonnegative
  have hs := shift_bounds
  norm_num [Milli] at hs
  have e : base = ell * ((sigma ψ q b₀ / (commonTime ψ q * ψ q)) * ψ q) := by
    unfold base
    have hp := bump.time_positive
    field_simp
    ring
  rw [e,ell]
  have lo := mul_le_mul_of_nonneg_right hs.1 hv.le
  have hi := mul_le_mul_of_nonneg_right hs.2 hv.le
  constructor <;> linarith only [lo,hi,magnitude.1,hv]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.reduced_fast
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.reduced_slow
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.shift
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.shift_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.magnitude
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.base_range
