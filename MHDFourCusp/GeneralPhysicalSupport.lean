import MHDFourCusp.FormationBall
import MHDFourCusp.FormationLift

/-!
# Compatible Sobolev perturbations in a fixed longitudinal support interval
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

/-- The compatible closed support space on [-D,D] times the two-torus.
This definition uses only equivalence classes at arbitrary Sobolev order. -/
def supported (N : ℕ) (D : ℝ) : Submodule ℝ (H N) where
  carrier := {Z | ∀ᵐ z : Space, D < |z 0| → lift (embed N Z) z = 0}
  zero_mem' := by
    simp only [map_zero,mem_setOf_eq]
    filter_upwards [lift_zero] with z hz _
    exact hz
  add_mem' := by
    intro X Y hx hy
    rw [mem_setOf_eq,map_add]
    filter_upwards [hx,hy,lift_add_ae (embed N X) (embed N Y)] with z hX hY eq hz
    rw [eq,Pi.add_apply,hX hz,hY hz,add_zero]
  smul_mem' := by
    intro r X hx
    rw [mem_setOf_eq,map_smul]
    filter_upwards [hx,lift_smul_ae r (embed N X)] with z hX eq hz
    rw [eq,Pi.smul_apply,hX hz,smul_zero]

theorem supported_closed (N : ℕ) (D : ℝ) : IsClosed (supported N D : Set (H N)) := by
  apply IsSeqClosed.isClosed
  intro X Z hx lim
  have conv : Tendsto (fun j => embed N (X j)) atTop (𝓝 (embed N Z)) :=
    (embed N).continuous.continuousAt.tendsto.comp lim
  obtain ⟨k,_,ae⟩ := (tendstoInMeasure_of_tendsto_Lp conv).exists_seq_tendsto_ae
  have sub : ∀ᵐ z : Space, ∀ j, D < |z 0| → lift (embed N (X j)) z = 0 :=
    ae_all_iff.mpr hx
  change ∀ᵐ z : Space, D < |z 0| → lift (embed N Z) z = 0
  filter_upwards [sub,cover_ae ae] with z hZ atZ outside
  exact tendsto_nhds_unique atZ (tendsto_const_nhds.congr'
    (Eventually.of_forall fun j => (hZ (k j) outside).symm))

theorem supported_iff (hN : 2 ≤ N) (Z : H N) :
    Z ∈ supported N D ↔ ∀ z : Space, D < |z 0| → representative (embed N Z) z = 0 := by
  let U := {z : Space | D < |z 0|}
  have openU : IsOpen U := isOpen_lt continuous_const (continuous_apply _).abs
  have cont : Continuous (representative (embed N Z)) :=
    Weak.continuous (J := words Z.val) (α := []) Z.property.1 hN
  change (∀ᵐ z : Space, D < |z 0| → lift (embed N Z) z = 0) ↔ _
  constructor
  · intro h
    have agree : representative (embed N Z) =ᵐ[volume.restrict U] (0 : Space → State) := by
      rw [Filter.EventuallyEq,ae_restrict_iff' openU.measurableSet]
      filter_upwards [representative_ae (embed N Z),h] with z eq hz hu
      exact eq.trans (hz hu)
    exact fun z hz => Measure.eqOn_open_of_ae_eq agree openU cont.continuousOn
      continuous_const.continuousOn (show z ∈ U from hz)
  intro h
  filter_upwards [representative_ae (embed N Z)] with z eq hz
  exact eq.symm.trans (h z hz)

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.supported_closed
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.supported_iff
