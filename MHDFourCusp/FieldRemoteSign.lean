import MHDFourCusp.FieldRemoteShift
import MHDFourCusp.FieldRemoteLower

/-!
# Opposite signs of the time difference with the same two compressions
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

theorem gain_lower : 108/1000000 < gain := by
  have f₀ : 0 < 2*fast b₀ := by linarith only [narrow_fast.1]
  have f₁ : 2*fast b₀ < 4 := by linarith only [narrow_fast.2]
  have den := (mul_lt_of_lt_one_right f₀ magnitude.2).trans f₁
  obtain ⟨_,_,_,_,_,_,_,hz,_⟩ := table_fast
  have z := hz.1
  norm_num at z
  have h : 424/1000 ≤ Z b₀ .rightFast .leftFast .rightSlow := by linarith only [z]
  have e := mul_le_mul h energy_strict.le (by norm_num) (by linarith only [h])
  rw [gain,lt_div_iff₀ (mul_pos f₀ Bump.m_pos),width]
  linarith only [den,e]

theorem gain_pos : 0 < gain := by linarith only [gain_lower]

theorem endpoint_bounds : signal 0 < 0 ∧ 27/1000000 < gain * (1/2)^2 ∧
    1483/100000000 < signal (1/2) := by
  unfold signal
  refine ⟨?_,?_,?_⟩ <;> linarith only [base_range.1,base_range.2,gain_lower]

theorem signs :
    sigma (profile 0) point b₀ < 0 ∧ 0 < sigma (profile (1/2)) point b₀ := by
  rw [shift (by norm_num : (0:ℝ) ∈ Icc 0 (1/2)),
    shift (by norm_num : (1/2:ℝ) ∈ Icc 0 (1/2))]
  exact ⟨mul_neg_of_pos_of_neg bump.time_positive endpoint_bounds.1,
    mul_pos bump.time_positive (by linarith only [endpoint_bounds.2.2])⟩

theorem signal_mono : StrictMonoOn signal (Ici 0) := by
  intro a ha b _ lt
  exact add_lt_add_left (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt ha (by decide : (2:ℕ) ≠ 0))
    gain_pos) _

/-- This root concerns the bounded coefficient. The time expansion need
not determine the order of the actual surfaces at the root itself. -/
theorem signal_zero :
    ∃ t ∈ Ioo (0:ℝ) (1/2), ∀ θ ∈ Icc (0:ℝ) (1/2),
      sigma (profile θ) point b₀ = 0 ↔ θ = t := by
  have hc : Continuous signal := by unfold signal; fun_prop
  have he : 0 ∈ Ioo (signal 0) (signal (1/2)) :=
    ⟨endpoint_bounds.1,by linarith only [endpoint_bounds.2.2]⟩
  obtain ⟨t,ht,et⟩ := intermediate_value_Ioo (by norm_num) hc.continuousOn he
  refine ⟨t,ht,?_⟩
  intro θ h
  rw [shift h,mul_eq_zero,or_iff_right bump.time_positive.ne',← et]
  exact ⟨fun e => signal_mono.injOn h.1 ht.1.le e,congrArg _⟩

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.gain_lower
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.gain_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.endpoint_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.signs
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.signal_mono
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.signal_zero
