import MHDFourCusp.HighPlanePull

/-! Derivatives of the rescaled physical state remain uniformly
bounded in the pressure label, including the zeroth word. On the
exterior this can be returned to Cartesian coordinates without a
vanishing Jacobian. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Chain Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open MHD.PressureWord (Index Word Q jet step jet_cons jet_congr)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

def scaledOldD (j : Bool) (c : Σ₀) (z : Point) := c.ε⁻¹ • oldD j c z

theorem scaled_oldD_jets (n : ℕ) (j : Bool) :
    PlaneJets 𝓕 original n (scaledOldD j) := by
  have hf : PlaneJets 𝓕 original n (fun c z k => scaledOldD j c z k) := by
    apply PlaneJets.pi
    intro k
    apply old_scaled n (stateRow j k) (f := fun c z => oldD j c z k)
      (w := fun c => c.ε⁻¹) (D := 1)
      (fun c => (coord k).contDiff.comp_contDiffOn (oldD_smooth j c))
      (fun c => oldD_eq j c k)
    intro c
    have hs : Mixed.Row.scale 3 c.ε (stateRow j k) ≤ c.ε := by
      cases j with
      | true => exact le_rfl
      | false =>
        change c.ε^3 ≤ c.ε
        simpa using pow_le_pow_of_le_one c.pos.le c.small (by decide : 1 ≤ 3)
    rw [abs_of_pos (inv_pos.mpr c.pos),inv_mul_le_iff₀ c.pos,mul_one]
    exact hs
  exact hf.linear (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Slot => ℝ)).symm.toContinuousLinearMap

def scaledOldState (c : Σ₀) (z : Point) := c.ε⁻¹ • (c.w.ch.state z - MHD.rest)

theorem scaled_state_jets (n : ℕ) :
    PlaneJets 𝓕 original n (scaledOldState (i := i) (ρ := ρ) (L := L) (B := B)) := by
  have hr (c : Σ₀) : ContDiffAt ℝ ∞ (scaledOldState c) (original c) :=
    contDiffAt_const.smul ((c.w.ch.value.smooth.contDiffAt (inside_closed (original_box c))).sub contDiffAt_const)
  have hv : Uniform 𝓕 (fun c : Σ₀ => scaledOldState c (original c)) := by
    apply Uniform.of_le (C := L)
    filter_upwards [] with c
    unfold scaledOldState
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr c.pos),inv_mul_le_iff₀ c.pos]
    simpa only [mul_comm c.ε L] using c.accuracy.state
  cases n with
  | zero => exact PlaneJets.zero hr hv
  | succ n =>
    refine PlaneJets.step hr hv ?_
    intro j
    apply (scaled_oldD_jets (i := i) (ρ := ρ) (L := L) (B := B) n j).congr
    intro c
    filter_upwards [original_open c] with z hz
    have hf := c.w.ch.value.smooth.contDiffAt (inside_closed hz)
    unfold scaledOldD scaledOldState
    rw [Chain.directional,fderiv_const_smul ((hf.sub contDiffAt_const).differentiableAt (by simp)),
      fderiv_sub (hf.differentiableAt (by simp)) (differentiableAt_const MHD.rest),fderiv_const]
    simp only [sub_zero,ContinuousLinearMap.smul_apply]
    rw [← fderivWithin_of_mem_nhds (inside_closed hz)]
    simp [oldD, Chart.dz, Sample.start]

theorem scaled_pressure_state_word (α : Word) :
    Uniform 𝓕 (fun c : Σ₀ => jet α (liftOld c (scaledOldState c)) c.p) :=
  lift_bound (scaled_state_jets (i := i) (ρ := ρ) (L := L) (B := B) α.length) α le_rfl

end MHDFourCusp.Terminal.EntranceCell.Dilation
end

#print axioms MHDFourCusp.Terminal.EntranceCell.Dilation.scaled_pressure_state_word
