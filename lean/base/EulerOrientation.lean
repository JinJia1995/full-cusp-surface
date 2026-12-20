import EulerNormal
import EulerRegular

/-!
# Orientation of the acoustic fields at zero transverse slope

On the plane branch the speed is linear in the state. Its derivative
in the chosen polarization is the sum of the velocity contribution −1
and the sound speed contribution −κ on both acoustic branches.
-/
namespace Cusp.Euler

variable {n : ℕ}

theorem speed_plane (κ s : ℝ) (U : State n) :
    speed κ s (U,0) = U (some 0) + s * (κ * U none) := by
  simp [speed]

theorem matrix_plane (κ s : ℝ) (U v : State n) :
    matrix κ s (U,0) v = C κ 0 U v - speed κ s (U,0) • v := by
  simp [matrix]

theorem speed_plane_derivative (κ s : ℝ) (U v : State n) :
    fderiv ℝ (speed κ s) (U,0) (v,0) = v (some 0) + s * (κ * v none) := by
  let I := ContinuousLinearMap.inl ℝ (State n) (Fin n → ℝ)
  let L : State n →L[ℝ] ℝ := proj (some 0) + s • (κ • proj none)
  have linear : speed κ s ∘ I = L := funext (speed_plane κ s)
  have diff := (speed_smooth n κ s).differentiable (by simp) (I U)
  have chain := diff.hasFDerivAt.comp U I.hasFDerivAt
  rw [linear] at chain
  exact DFunLike.congr_fun (chain.unique L.hasFDerivAt) v

theorem oriented_eq {κ s : ℝ} (hs : s^2 = 1) (U : State n) :
    fderiv ℝ (speed κ s) (U,0) (pol s (U,0),0) = -(1+κ) := by
  rw [speed_plane_derivative,pol_zero,pol_none,len_zero,inv_one]
  calc
    -1 + s * (κ * -s) = -(1 + κ * s^2) := by ring
    _ = -(1+κ) := by rw [hs,mul_one]

theorem oriented {κ s : ℝ} (hk : 0 < κ) (hs : s^2 = 1) (U : State n) :
    fderiv ℝ (speed κ s) (U,0) (pol s (U,0),0) < 0 := by
  rw [oriented_eq hs]
  exact neg_lt_zero.mpr (add_pos zero_lt_one hk)

end Cusp.Euler
