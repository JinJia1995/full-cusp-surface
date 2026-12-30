import MHDFourCusp.TiltedRestart27Weak

/-!
# Almost everywhere identities on the periodic cover

A single fundamental rectangle gives the physical L² norm but does
not suffice for a test on the whole cover. Here each point lies in
the interior of a translated rectangle. Compact exhaustion transfers
null sets and identities of cylindrical L² classes to arbitrary tests.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev

open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open LocalConstruction (covered_transverse_cell_preserves coordinates3)
open scoped ContDiff InnerProductSpace

def rectangle (x : Space) : Set Space :=
  let b := x 1-length/2
  let c := x 2-length/2
  coordinates3 ⁻¹' (univ ×ˢ (Icc b (b+length) ×ˢ Icc c (c+length)))

theorem rectangle_volume (x : Space) :
    MeasurePreserving quotient (volume.restrict (rectangle x)) volume :=
  covered_transverse_cell_preserves _ _

theorem rectangle_nhds (x : Space) : rectangle x ∈ 𝓝 x := by
  let b := x 1-length/2
  let c := x 2-length/2
  let U : Set Space := {z | z 1 ∈ Ioo b (b+length)} ∩ {z | z 2 ∈ Ioo c (c+length)}
  have hU : IsOpen U := (isOpen_Ioo.preimage (continuous_apply 1)).inter
    (isOpen_Ioo.preimage (continuous_apply 2))
  have hx : x ∈ U := by
    change (b < x 1 ∧ x 1 < b+length) ∧ c < x 2 ∧ x 2 < c+length
    dsimp only [b,c]
    exact ⟨⟨by linarith [length_pos],by linarith [length_pos]⟩,
      by linarith [length_pos],by linarith [length_pos]⟩
  apply mem_of_superset (hU.mem_nhds hx)
  rintro z ⟨hz,hz'⟩
  exact ⟨mem_univ _,Ioo_subset_Icc_self hz,Ioo_subset_Icc_self hz'⟩

theorem cover_ae {P : TorusCylinder → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ z : Space ∂volume, P (quotient z) := by
  have compact (K : Set Space) (hK : IsCompact K) :
      ∀ᵐ z ∂volume.restrict K, P (quotient z) := by
    obtain ⟨I,_,hI⟩ := hK.elim_nhds_subcover rectangle (fun x _ => rectangle_nhds x)
    apply Filter.Eventually.filter_mono (ae_mono (Measure.restrict_mono hI le_rfl))
    exact (ae_restrict_biUnion_finset_iff rectangle I _).mpr fun x _ =>
      (rectangle_volume x).quasiMeasurePreserving.ae h
  have he := (ae_restrict_iUnion_iff (fun n : ℕ => Metric.closedBall (0 : Space) (n : ℝ))
    (μ := volume) (fun z => P (quotient z))).mpr fun n => compact _ (isCompact_closedBall _ _)
  rwa [Metric.iUnion_closedBall_nat,Measure.restrict_univ] at he

theorem lift_zero : lift 0 =ᵐ[volume] (0 : Space → State) :=
  cover_ae (P := fun x => (0 : Mode) x = 0) (Lp.coeFn_zero State 2 volume)

theorem lift_add_ae (v w : Mode) : lift (v+w) =ᵐ[volume] lift v + lift w :=
  cover_ae (P := fun x => (v+w) x = v x + w x) (Lp.coeFn_add v w)

theorem lift_smul_ae (r : ℝ) (v : Mode) : lift (r • v) =ᵐ[volume] r • lift v :=
  cover_ae (P := fun x => (r • v) x = r • v x) (Lp.coeFn_smul r v)

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.cover_ae
