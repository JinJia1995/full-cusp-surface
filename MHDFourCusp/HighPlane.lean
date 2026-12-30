import MHDFourCusp.HighPlanePull

/-!
# Uniform reference bounds at the incoming strip

We bound every fixed word of the plane state, and every nonempty word
of the position. The position itself can grow with the travel time.
The only inverse in the proof is the original pressure slope. Thus the
constants do not depend on the small spacing in the pressure chart.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.Dilation
open Cusp Filter Set Topology
open MHD MHD.PlaneEquations MHD.Pressure Regional
open MHD.PressureWord (Index Word Q jet step jet_cons jet_congr)
open scoped ContDiff
variable {ρ L B : ℝ} {i : Family}
local notation "Σ₀" => Sample i ρ L B
local notation "𝓕" => Sample.incoming i ρ L B

def oldState (c : Σ₀) (z : Point) : Q :=
  (c.w.ch.state z,(c.w.ch.position 1 0 z * (c.w.μ z)⁻¹,0),oldResidual c z,0)

theorem old_state_jets (n : ℕ) :
    PlaneJets 𝓕 original n (oldState (i := i) (ρ := ρ) (L := L) (B := B)) := by
  have hk : PlaneJets 𝓕 original n (fun _ _ => (0 : PressureRows.Slopes)) :=
    PlaneJets.const (Uniform.const 𝓕 _)
  have hw : PlaneJets 𝓕 original n (fun _ _ => (0 : PressureRows.Bundle)) :=
    PlaneJets.const (Uniform.const 𝓕 _)
  have hj := (spacing_jets (i := i) (ρ := ρ) (L := L) (B := B) n).mul (inv_slope_jets n)
  exact (state_jets n).prod ((hj.prod hk).prod ((residual_jets n).prod hw))

theorem old_state_eq (c : Σ₀) : liftOld c (oldState c) = planeState c.w ∘ planeProj := by
  funext z
  simp only [liftOld,oldState,planeState,oldResidual,Function.comp_apply,
    Window.Z,Window.J,Window.V,Sample.weak,div_eq_mul_inv,denom,
    regular_scale i _ c.pos.ne']

/-- The reference state, including the residual V, is uniformly bounded
to any fixed order in the original pressure units. -/
theorem plane_state (α : Word) :
    Uniform 𝓕 (fun c : Σ₀ => jet α (planeState c.w ∘ planeProj) c.p) := by
  apply (lift_bound (old_state_jets (i := i) (ρ := ρ) (L := L) (B := B) α.length) α le_rfl).congr
  exact Eventually.of_forall fun c => by simp only [old_state_eq]

private theorem trajectory_derivatives (n : ℕ) (j : Bool) :
    PlaneJets 𝓕 original n (fun c : Σ₀ =>
      Chain.directional axis j (c.w.ch.position 0 0)) := by
  have hd (c : Σ₀) {z : Point} (hz : z ∈ past c.start (c.τ i) (c.a i)) :
      fderiv ℝ (c.w.ch.position 0 0) z =
        Mixed.differential (c.w.ch.position 0 1 z) (c.w.ch.position 1 0 z) :=
    ((c.w.ch.trajectory.gradient 0 0 z
      ⟨Ioo_subset_Ioc_self hz.1,hz.2⟩).hasFDerivAt (inside_closed hz)).fderiv
  cases j with
  | true =>
    apply (spacing_jets (i := i) (ρ := ρ) (L := L) (B := B) n).congr
    intro c
    filter_upwards [original_open c] with z hz
    simp [Chain.directional,hd c hz,Mixed.differential_apply,axis]
  | false =>
    have ht : Tendsto (fun c : Σ₀ => c.w.ch.state (original c)) 𝓕 (𝓝 rest) :=
      Sample.tend_Z
    have hv := (state_jets (i := i) (ρ := ρ) (L := L) (B := B) n).smooth ht
      (eigenvalue_smooth i rest_oblique) (fun c => eigenvalue_smooth i (c.w.state_domain c.box))
    apply hv.congr
    intro c
    filter_upwards [original_open c] with z hz
    have he := c.w.ch.flow c.w.domain
      (show z ∈ closed c.start (c.τ i) (c.a i) from ⟨Ioo_subset_Ioc_self hz.1,hz.2⟩)
    simp only [Chain.directional,hd c hz,Mixed.differential_apply,axis,he,mul_one,mul_zero,add_zero]

/-- No bound on the undifferentiated position is needed. -/
theorem plane_position (α : Word) (hα : α ≠ []) :
    Uniform 𝓕 (fun c : Σ₀ => jet α (c.w.Φ ∘ planeProj) c.p) := by
  cases α with
  | nil => exact (hα rfl).elim
  | cons j α =>
    have hb := act_jets (f := fun c : Σ₀ => c.w.ch.position 0 0)
      (trajectory_derivatives α.length) (planeProj (Cartesian.e j))
    apply (lift_bound hb α le_rfl).congr
    refine Eventually.of_forall fun c => ?_
    dsimp only
    rw [jet_cons]
    have hs : ContDiffAt ℝ ∞ (c.w.ch.position 0 0) (original c) :=
      (c.w.ch.trajectory.smooth 0 0).contDiffAt (inside_closed (original_box c))
    exact (jet_congr (pull_derivative c hs j).symm α).self_of_nhds

end MHDFourCusp.Terminal.EntranceCell.Dilation
end
