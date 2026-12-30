import MHDFourCusp.FirstRescale

/-!
# Flexible physical disks for the first slice

The radius is independent of the amplitude. For exterior disks
take its inverse integer comparable to ε^30. For a regular point
of the central region the radius may instead be arbitrarily small.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber.CollarInverse (dilation normalized)
open scoped ContDiff

variable {ε r σ B : ℝ} {m L : ℕ} {x : Strip.Point 2} {f : Strip.Point 2 → State}

theorem inverse_radius (hr : r ∈ Ioc (0:ℝ) 1) :
    ∃ L : ℕ, 0 < (L:ℝ) ∧ r/2 ≤ (L:ℝ)⁻¹ ∧ (L:ℝ)⁻¹ ≤ r := by
  let L := ⌈r⁻¹⌉₊
  have lower : r⁻¹ ≤ (L:ℝ) := Nat.le_ceil _
  have upper : (L:ℝ) < r⁻¹+1 := Nat.ceil_lt_add_one (inv_pos.mpr hr.1).le
  have hL : 0 < (L:ℝ) := (inv_pos.mpr hr.1).trans_le lower
  refine ⟨L,hL,?_,?_⟩
  · rw [← one_div,le_div_iff₀ hL]
    have u := mul_lt_mul_of_pos_left upper hr.1
    rw [mul_add,mul_inv_cancel₀ hr.1.ne',mul_one] at u
    linarith only [u,hr.2]
  simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hr.1) lower

theorem ready_scaled (he : 0 < ε) (hL : 0 < (L:ℝ))
    (data : ∀ y, ‖y-x‖ ≤ 2*(L:ℝ)⁻¹ →
      ContDiffAt ℝ ∞ f y ∧ ‖f y-MHD.rest‖ ≤ B*ε ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ m → ((L:ℝ)⁻¹)^n*‖iteratedFDeriv ℝ n f y‖ ≤ B*ε) :
    Ready m B ε L x f := by
  intro z hz
  have hs := inv_pos.mpr hL
  obtain ⟨smooth,near,bound⟩ := data (x+(L:ℝ)⁻¹ • z) (by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_comm]
    exact mul_le_mul_of_nonneg_right hz hs.le)
  let w := fun y => f (x + (L:ℝ)⁻¹ • y)
  have hw : ContDiffAt ℝ ∞ w z := smooth.comp z
    (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id))
  have diff := hw.sub (contDiffAt_const (c := MHD.rest))
  refine ⟨contDiffAt_const.smul diff,?_⟩
  intro n hn
  have le : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  change ‖iteratedFDeriv ℝ n (normalized ε (L:ℝ)⁻¹ x MHD.rest f) z‖ ≤ B
  unfold normalized
  rw [iteratedFDeriv_const_smul_apply' (diff.of_le le)]
  refine (norm_smul_le ε⁻¹ (iteratedFDeriv ℝ n (fun y => w y - MHD.rest) z)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_comm ε]
  by_cases h : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero]
    exact near
  have ider : iteratedFDeriv ℝ n (fun y => w y - MHD.rest) z = iteratedFDeriv ℝ n w z := by
    simp only [sub_eq_add_neg]
    rw [iteratedFDeriv_add_apply' (hw.of_le le) contDiffAt_const,
      iteratedFDeriv_const_of_ne h,Pi.zero_apply,add_zero]
  rw [ider]
  exact (dilation f x z hs n).trans (bound n (by omega) hn)

theorem disk_fee (he : ε ∈ Ioc (0:ℝ) 1) (hs : 0 < σ) (hσ : σ ≤ ε^30)
    (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ≤ B*(ε^(28*n))⁻¹) :
    σ^n*v ≤ B*ε := by
  have hε := he.1
  refine (mul_le_mul_of_nonneg_left hv (pow_pos hs n).le).trans ?_
  rw [← mul_assoc,mul_comm _ B,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_succ']
  refine (pow_le_pow_left₀ hs.le hσ n).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hε.le he.2 (by omega)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.ready_scaled
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.disk_fee
