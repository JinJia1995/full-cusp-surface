import MHDFourCusp.PeakExamples
import MHDFourCusp.PeakNearTimes

/-!
# Velocity of physical size ε² satisfies the smaller-scale hypotheses
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {U : ℝ → ℝ}

theorem Local.scaled (h : Local U) :
    SmoothFamily (fun t : Icc (0:ℝ) 1 => t.val • U) (9/10) := by
  refine ⟨fun _ => contDiff_const.smul h.smooth,fun s x hx => ?_,?_⟩
  · rw [Pi.smul_apply,h.off x hx,smul_zero]
  intro n
  have e (s x : ℝ) : iteratedDeriv n (s • U) x = s • iteratedDeriv n U x :=
    iteratedDeriv_const_smul (contDiff_infty.mp h.smooth n).contDiffAt s
  simp_rw [e]
  have c := (contDiff_infty.mp h.smooth n).continuous_iteratedDeriv n le_rfl
  exact (continuous_subtype_val.comp continuous_fst).smul (c.comp continuous_snd)

theorem Local.below (h : Local U) (η : ℝ) (he : 0 < η) :
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, Small 2 (η*Real.sqrt ε) (ε • U) := by
  have g : ∀ᶠ t in 𝓝 (0:ℝ), ∀ k : Fin 3, ∀ x,
      Real.sqrt t*|iteratedDeriv k.val U x| < η := by
    refine eventually_all.mpr fun k => ?_
    obtain ⟨C,hC⟩ := h.bound k.val
    have a : ∀ᶠ t in 𝓝 (0:ℝ), Real.sqrt t*C < η :=
      (Real.continuous_sqrt.mul continuous_const).continuousAt.eventually_lt continuousAt_const
        (by simpa using he)
    exact a.mono fun t ht x => (mul_le_mul_of_nonneg_left (hC x) (Real.sqrt_nonneg t)).trans_lt ht
  obtain ⟨e,he,_,l⟩ := right_interval g
  refine ⟨e,he,?_⟩
  intro ε hε k hk x
  have a := l ε (Ioo_subset_Icc_self hε) ⟨k,by omega⟩ x
  have b := mul_lt_mul_of_pos_right a (Real.sqrt_pos.mpr hε.1)
  rw [mul_right_comm,Real.mul_self_sqrt hε.1.le] at b
  rw [iteratedDeriv_const_smul (contDiff_infty.mp h.smooth k).contDiffAt,
    smul_eq_mul,abs_mul,abs_of_pos hε.1]
  exact b

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Local.scaled
#print axioms MHDFourCusp.MHD.General.OnePeak.Local.below
