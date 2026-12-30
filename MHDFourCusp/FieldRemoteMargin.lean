import MHDFourCusp.FieldRemoteSign

/-!
# Uniform bounds for the time difference on either side of the coefficient zero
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

variable {θ a : ℝ}

def rate (a : ℝ) := commonTime ψ q * gain * a

theorem rate_pos (ha : 0 < a) : 0 < rate a := mul_pos (mul_pos bump.time_positive gain_pos) ha

theorem factor (h : θ ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hz : sigma (profile a) point b₀ = 0) :
    sigma (profile θ) point b₀ = rate (a+θ) * (θ-a) := by
  rw [shift h]
  rw [shift (Ioo_subset_Icc_self ha)] at hz
  unfold signal at hz ⊢
  unfold rate
  linear_combination hz

theorem time_distance (h : θ ∈ Icc (0:ℝ) (1/2)) (ha : a ∈ Ioo (0:ℝ) (1/2))
    (hz : sigma (profile a) point b₀ = 0) :
    (θ ≤ a → rate a * (a-θ) ≤ -sigma (profile θ) point b₀) ∧
    (a ≤ θ → rate a * (θ-a) ≤ sigma (profile θ) point b₀) := by
  rw [factor h ha hz]
  have e : rate a ≤ rate (a+θ) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.1) (mul_pos bump.time_positive gain_pos).le
  constructor
  · intro le
    rw [← mul_neg,neg_sub]
    exact mul_le_mul_of_nonneg_right e (sub_nonneg.mpr le)
  exact fun le => mul_le_mul_of_nonneg_right e (sub_nonneg.mpr le)

theorem outside_band {K ε d : ℝ} (hk : 0 < K) (he : 0 < ε) (ha : 0 < a)
    (hd : 2*K/rate a*ε < d) : 0 < d ∧ 2*K*ε < rate a*d := by
  have hr := rate_pos ha
  rw [div_mul_eq_mul_div,div_lt_iff₀ hr,mul_comm d] at hd
  exact ⟨pos_of_mul_pos_right (lt_trans (by positivity) hd) hr.le,hd⟩

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.rate_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.factor
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.time_distance
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.outside_band
