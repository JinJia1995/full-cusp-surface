import MHDFourCusp.FieldRemoteIntegral

/-!
# The change of the (1,5) crossing integral for family 7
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

open MeasureTheory
variable {i j k : Family}

theorem ordinary_crossing (θ : ℝ) (hd : 0 < Δ b₀ i j) (h : Ordinary (rayRatio i j k)) :
    crossing (profile θ) point b₀ i j k = ell * crossing ψ q b₀ i j k := by
  rw [along_ray _ _ hd,along_ray _ _ hd]
  change (Δ b₀ i j)⁻¹ * (∫ u in Ioi (0:ℝ), along θ (rayRatio i j k) u) = _
  rw [ordinary_integral θ _ h,mul_left_comm]

theorem ff_eq : Δ b₀ .rightFast .leftFast = 2*fast b₀ := by
  rw [Δ,fast_c critical_mem rfl,fast_c critical_mem rfl]
  norm_num [Family.sign]
  ring

def increment (θ : ℝ) := θ^2 * width * energy / (2*fast b₀)

theorem matched_crossing (θ : ℝ) :
    crossing (profile θ) point b₀ .rightFast .leftFast .rightSlow =
      ell * crossing ψ q b₀ .rightFast .leftFast .rightSlow + increment θ := by
  have hd := lt_of_lt_of_le (by norm_num [ff] : 0 < ff) gap_ff
  rw [along_ray _ _ hd,along_ray _ _ hd,same_ray,ff_eq]
  change (2*fast b₀)⁻¹ * (∫ u in Ioi (0:ℝ), along θ ratio u) = _
  rw [matched_integral,increment]
  ring

theorem fast_sum (θ : ℝ) :
    interaction (profile θ) point b₀ .rightFast =
      ell * interaction ψ q b₀ .rightFast + Z b₀ .rightFast .leftFast .rightSlow * increment θ := by
  obtain ⟨h₁,h₃,_⟩ := ordinary_five
  have e₁ := ordinary_crossing θ ((show 0 < ff by norm_num [ff]).trans_le gap_ff) h₁
  have e₃ := ordinary_crossing θ ((show 0 < fs by norm_num [fs]).trans_le gap_fs) h₃
  simp only [interaction,three,
    show others .rightFast 0 = .leftFast from rfl,
    show others .rightFast 1 = .leftSlow from rfl,
    show others .rightFast 2 = .rightSlow from rfl,e₁,e₃,matched_crossing]
  ring

theorem slow_sum (θ : ℝ) :
    interaction (profile θ) point b₀ .rightSlow = ell * interaction ψ q b₀ .rightSlow := by
  obtain ⟨_,_,h₄,h₅,h₆⟩ := ordinary_five
  have e₄ := ordinary_crossing θ ((show 0 < fs by norm_num [fs]).trans_le gap_sf) h₄
  have e₅ := ordinary_crossing θ ((show 0 < fs by norm_num [fs]).trans_le gap_sf) h₅
  have e₆ := ordinary_crossing θ ((show 0 < ss by norm_num [ss]).trans_le gap_ss) h₆
  simp only [interaction,three,
    show others .rightSlow 0 = .leftFast from rfl,
    show others .rightSlow 1 = .leftSlow from rfl,
    show others .rightSlow 2 = .rightFast from rfl,e₄,e₅,e₆]
  ring

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ordinary_crossing
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ff_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.matched_crossing
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.fast_sum
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.slow_sum
