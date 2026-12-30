import MHDFourCusp.GeneralPhysicalSupport
import FriedrichsNativeSlice

/-!
# Square integrable modes for continuous periodic data of bounded longitudinal support
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace
variable {N : ℕ} {D : ℝ}
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

theorem continuous_mode {f : Space → State}
    (hf : Continuous f) (hp : GraphStep.Periods f)
    (hz : ∀ z : Space, D < |z 0| → f z = 0) :
    ∃ v : Mode, lift v =ᵐ[volume] f := by
  let k : TorusCylinder → State := LocalConstruction.descendSlice f
  have meas : Measurable k := hf.measurable.comp LocalConstruction.measurable_cylinderSection
  have pull : k ∘ quotient = f :=
    LocalConstruction.descendSlice_cover (p := length) (q := length) f (hp 0) (hp 1)
  have sq : MemLp f 2 (volume.restrict cylinder) := by
    apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
    let S : Set Space := {z | |z 0| ≤ D}
    have hS : MeasurableSet S :=
      (isClosed_le (continuous_apply _).abs continuous_const).measurableSet
    have support : Function.support (fun z => ‖f z‖^2) ⊆ S := by
      intro z hm
      change |z 0| ≤ D
      apply le_of_not_gt
      intro h
      change ‖f z‖^2 ≠ 0 at hm
      rw [hz z h,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hm
      exact hm rfl
    apply (integrableOn_iff_integrable_of_support_subset support).mp
    have eq : S ∩ cylinder = cell D := by
      ext z
      exact mem_cell.symm
    rw [IntegrableOn,Measure.restrict_restrict hS,eq]
    exact (hf.norm.pow 2).continuousOn.integrableOn_Icc
  have hs : MemLp k 2 (volume : Measure TorusCylinder) := by
    rw [← cover_measure.map_eq,memLp_map_measure_iff meas.aestronglyMeasurable
      cover_measure.measurable.aemeasurable,pull]
    exact sq
  refine ⟨hs.toLp k,?_⟩
  filter_upwards [cover_ae (P := fun z => hs.toLp k z = k z) hs.coeFn_toLp] with z h
  exact h.trans (congrFun pull z)

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.continuous_mode
