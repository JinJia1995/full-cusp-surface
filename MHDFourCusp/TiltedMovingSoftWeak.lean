import MHDFourCusp.TiltedMovingSoftNative
import MHDFourCusp.TiltedMovingSoftTame
import MHDFourCusp.TiltedMaterialLoad

/-!
# Transverse error from the weak source and its time commutator
-/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureEnergy (Graph Col Coeff vec Fields partialD totalDiv)
open PressureRows (Chart Axis D HasD dy db clockChange Eigen)
open Divergence (dt)
open Recovery.Product
open Joint.Higher (plainSize plain_geometry_and_state)
open scoped ContDiff

namespace NativeData
variable (d : NativeData) {w : ℝ}

theorem weak_state_tame_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U) :
    Tame (d.N-1) w ((d.plain w) / (d.ε * Real.sqrt d.J)) d.U d.zN d.x := by
  have ht := plain_weak_tame d.q d.F d.x d.N w d.ε d.U hw.1 (h.lower.trans_le h.min) h.spacing
    h.amp h.amp_le h.low_one h.state_smooth hlow
  intro β hβ
  have hi := ht β (by omega)
  exact ⟨fun h₀ => hi.sup (by omega),hi.high⟩

theorem weak_source_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U) (α : Word) (hα : α ∈ d.I) :
    w ^ (power α + 3/10) * (Real.sqrt d.J * ‖d.weakSource α‖) ≤ d.weakSourceCost * (d.plain w) := by
  obtain ⟨hα₀,hα₁,_⟩ := d.orders hα
  let T := (d.plain w) / (d.ε * Real.sqrt d.J)
  have hj : 0 < Real.sqrt d.J := Real.sqrt_pos_of_pos (h.lower.trans_le h.min)
  have hT : 0 ≤ T := div_nonneg (show 0 ≤ d.plain w from Real.sqrt_nonneg _) (mul_nonneg h.amp.le hj.le)
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hΓ : 0 ≤ d.Γ :=
    (norm_nonneg (jet [] (clockScalar (F := Grad Q →L[ℝ] Rows)
      (fun y => clockWeight (d.g y) (lowerClockSlope d.t d.g y) none)) d.x)).trans
        (h.branches none [] (by simp))
  have hb : w ^ power α * ‖d.weakSource α‖ ≤ d.weakSourceCost * (d.ε*T) :=
    row_source_bound d.e d.zN d.g (lowerClockSlope d.t d.g) d.x α (d.N-1)
      hw.1 hw.2 hT h.amp.le h.amp_le (zero_le_one.trans h.low_one)
      ((norm_nonneg (clockMaskCLM none)).trans (h.mask none)) hΓ
      ((norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv)
      ((norm_nonneg (step none d.θ d.x)).trans (h.parameter_deriv none))
      hα₀ hα₁ h.clock_smooth h.lapse.ne' h.slope_smooth hz h.normalized.self_of_nhds
      h.center h.composition (d.weak_state_tame_at h hw hlow) h.mask h.branches h.op_deriv
      (fun i _ => h.parameter_deriv i)
  have heq : d.ε * Real.sqrt d.J * T = (d.plain w) :=
    mul_div_cancel₀ _ (mul_pos h.amp hj).ne'
  apply weaken hw.1 hw.2 (s := power α)
    (by linarith) (mul_nonneg hj.le (norm_nonneg _))
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hb hj.le).trans_eq ?_
  conv_rhs => rw [← heq]
  ring

theorem weak_slot_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1) (α : Word) (hα : α ∈ d.I) :
    w ^ (power α + 3/10) * (Real.sqrt d.J * ‖d.weakTime α‖) ≤ d.weakSlotCost * (d.plain w) := by
  have hN := (d.orders hα).2.2
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hθ : ContDiffAt ℝ ∞ d.θ d.x :=
    hz.prodMk (h.clock_smooth.prodMk (contDiffAt_pi.mpr h.slope_smooth))
  have hC := mul_nonneg
    ((norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv)
    ((norm_nonneg (step none d.θ d.x)).trans (h.parameter_deriv none))
  rw [← mul_assoc]
  apply weak_time_sum (tiltedCoeff d.e ∘ d.θ) _ d.x α d.N _ _ (d.plain w) hN
    (mul_nonneg (Real.rpow_nonneg hw.1.le _) (Real.sqrt_nonneg _)) hC (show 0 ≤ d.plain w from Real.sqrt_nonneg _)
  · intro i
    exact row_step_bound d.e d.θ d.x i h.normalized.self_of_nhds h.lapse.ne'
      hθ h.op_deriv (h.parameter_deriv i)
  · intro i hi
    rw [mul_assoc]
    exact time_input_at d.q d.F d.x hi hN hw.1 hw.2 (h.lower.le.trans h.min) h.spacing h.amp h.amp_le h.state_smooth

theorem weak_projection_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U) (α : Word) (hα : α ∈ d.I) (i : Axis) :
    let b := c d.q d.p
    let X := Graph.diff (d.W α) d.p
    w ^ (power α + 3/10) * (Real.sqrt d.J *
      ‖b.ehat (lowerNativeRows b X) i‖) ≤ d.weakProjectionCost * (d.plain w) := by
  intro b X
  have he := sideProjection_native d.q d.e d.t d.d₀ d.g d.x α d.ε h.amp h.units
    h.time h.normal h.side h.clock h.valid h.inverse h.smooth h.state_smooth h.clock_smooth
    h.slope_smooth (h.word_diff α hα) h.normalized i
  let bN := (symbols d.e).coeff (d.zN d.x)
  change b.ehat (lowerNativeRows b X) i = sideProjection bN i (d.weakSource α - d.weakTime α) at he
  rw [he]
  have hV : ‖bN.V‖ ≤ d.P :=
    sideProjection_coefficient h.amp h.amp_le h.units h.normalized.self_of_nhds h.physical.V
  exact side_projection_residual bN i hV (Real.rpow_nonneg hw.1.le _)
    (d.weak_source_at h hw hlow α hα) (d.weak_slot_at h hw α hα)

end NativeData

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.weak_source_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.weak_slot_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.weak_projection_at
