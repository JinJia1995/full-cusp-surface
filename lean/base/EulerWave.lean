import EulerNormal
import EulerOrientation
import EulerKernel

/-!
# Plane acoustic profiles with prescribed speed

At zero transverse slope the acoustic eigenvector is independent of
the state. The speed has derivative −(1+κ) along this vector. Thus we
can prescribe the speed w by moving the reference state U along a
straight line. Positivity of the sound variable keeps this branch
separate from the other characteristic speeds.
-/
namespace Cusp.Euler
open scoped ContDiff
noncomputable section

variable {n : ℕ} {κ s : ℝ}

def profile (κ s : ℝ) (U : State n) (w : ℝ → ℝ) (x : ℝ) : State n :=
  U + ((speed κ s (U,0) - w x) / (1+κ)) • pol s (U,0)

theorem profile_speed (hk : 0 < κ) (hs : s^2 = 1) (U : State n) (w : ℝ → ℝ) (x : ℝ) :
    speed κ s (profile κ s U w x,0) = w x := by
  let d := (speed κ s (U,0) - w x) / (1+κ)
  have row : profile κ s U w x (some 0) = U (some 0) - d := by
    simp [profile,d,PiLp.add_apply,PiLp.smul_apply,sub_eq_add_neg]
  have sound : profile κ s U w x none = U none - d*s := by
    simp [profile,d,PiLp.add_apply,PiLp.smul_apply,sub_eq_add_neg]
  rw [speed_plane,row,sound]
  calc
    _ = speed κ s (U,0) - (1+κ*s^2)*d := by rw [speed_plane]; ring
    _ = w x := by
      rw [hs,mul_one,mul_div_cancel₀ _ (add_pos zero_lt_one hk).ne',sub_sub_cancel]

theorem profile_smooth (κ s : ℝ) (U : State n) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (profile κ s U w) :=
  contDiff_const.add (((contDiff_const.sub hw).div_const (1+κ)).smul contDiff_const)

theorem profile_wave (hk : 0 < κ) (hs : s^2 = 1) (U : State n)
    {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (x : ℝ) (hx : 0 < profile κ s U w x none) :
    C κ 0 (profile κ s U w x) (deriv (profile κ s U w) x) =
      w x • deriv (profile κ s U w) x := by
  have dw := (hw.differentiable (by simp) x).hasDerivAt
  have tangent : deriv (profile κ s U w) x =
      (-deriv w x / (1+κ)) • pol s (profile κ s U w x,0) :=
    ((((dw.const_sub (speed κ s (U,0))).div_const (1+κ)).smul_const
      (pol s (U,0))).const_add U).deriv
  have eig := acoustic hk hs (profile κ s U w x,0) hx
  rw [matrix_plane,profile_speed hk hs] at eig
  rw [tangent,map_smul,sub_eq_zero.mp eig,smul_comm]

end
end Cusp.Euler
