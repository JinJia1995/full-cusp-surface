import MHDFourCusp.FormationLift

/-!
# Compact test functionals on the cylindrical L² space

All tests, including those crossing period seams, give continuous
linear maps on the same quotient space. The operator norm is bounded
by the sum of the L² norms of the test on finitely many translates.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev

open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open LocalConstruction (coordinates3)
open scoped ContDiff InnerProductSpace

theorem rectangle_measurable (x : Space) : MeasurableSet (rectangle x) :=
  coordinates3.measurable (MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc))

private theorem sum_over (f : Space → ℝ) (hf : Integrable f) (hpos : ∀ x, 0 ≤ f x)
    (I : Finset Space) :
    (∫ x in ⋃ z ∈ I, rectangle z, f x) ≤ ∑ z ∈ I, ∫ x in rectangle z, f x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert z I hz ih =>
    rw [Finset.sum_insert hz,Finset.set_biUnion_insert,union_comm,← diff_union_self]
    rw [setIntegral_union disjoint_sdiff_left (rectangle_measurable z) hf.integrableOn hf.integrableOn,
      add_comm]
    exact add_le_add le_rfl ((setIntegral_mono_set hf.integrableOn
      (Eventually.of_forall hpos) (Eventually.of_forall (fun _ h => h.1))).trans ih)

variable {ψ : Space → ℝ}

private theorem rectangle_bound (hc : Continuous ψ) (hk : HasCompactSupport ψ) (x : Space) :
    ∃ B : ℝ, ∀ v : Mode, (∫ z in rectangle x, ‖ψ z • lift v z‖) ≤ B*‖v‖ := by
  let μ := volume.restrict (rectangle x)
  have hf : MemLp (fun z => ‖ψ z‖) 2 μ :=
    ((hc.memLp_of_hasCompactSupport hk (μ := volume) (p := 2)).mono_measure
      (Measure.restrict_le_self (s := rectangle x))).norm
  let a := hf.toLp _
  refine ⟨‖a‖,?_⟩
  intro v
  have hg : MemLp (fun z => ‖lift v z‖) 2 μ :=
    ((Lp.memLp v).comp_measurePreserving (rectangle_volume x)).norm
  let b := hg.toLp _
  have hb : ‖b‖ = ‖v‖ := by
    rw [show b = hg.toLp _ from rfl,Lp.norm_toLp,eLpNorm_norm,lift,
      eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable v) (rectangle_volume x),Lp.norm_def v]
  have eq : (∫ z in rectangle x, ‖ψ z • lift v z‖) = ⟪a,b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz hw
    change ‖ψ z • lift v z‖ = ⟪hf.toLp _ z,hg.toLp _ z⟫_ℝ
    rw [hz,hw,norm_smul]
    exact mul_comm _ _
  rw [eq,← hb]
  exact real_inner_le_norm a b

def testLinear (hc : Continuous ψ) (hk : HasCompactSupport ψ) : Mode →ₗ[ℝ] State where
  toFun v := ∫ z, ψ z • lift v z
  map_add' v w := by
    rw [← integral_add ((lift_locally v).integrable_smul_left_of_hasCompactSupport hc hk)
      ((lift_locally w).integrable_smul_left_of_hasCompactSupport hc hk)]
    apply integral_congr_ae
    filter_upwards [lift_add_ae v w] with z hz
    rw [hz,Pi.add_apply,smul_add]
  map_smul' r v := by
    rw [RingHom.id_apply,← integral_smul]
    apply integral_congr_ae
    filter_upwards [lift_smul_ae r v] with z hz
    rw [hz,Pi.smul_apply,smul_comm]

theorem test_bound (hc : Continuous ψ) (hk : HasCompactSupport ψ) :
    ∃ B : ℝ, ∀ v : Mode, ‖testLinear hc hk v‖ ≤ B*‖v‖ := by
  choose C hC using rectangle_bound hc hk
  obtain ⟨I,_,hI⟩ := hk.elim_nhds_subcover rectangle (fun z _ => rectangle_nhds z)
  refine ⟨∑ z ∈ I, C z,?_⟩
  intro v
  let f := fun z => ‖ψ z • lift v z‖
  have hi : Integrable f := ((lift_locally v).integrable_smul_left_of_hasCompactSupport hc hk).norm
  have eq : (∫ x in ⋃ z ∈ I, rectangle z, f x) = ∫ x, f x := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    have h : ψ x = 0 := by
      by_contra hn
      exact hx (hI (subset_tsupport ψ hn))
    simp only [f,h,zero_smul,norm_zero]
  rw [Finset.sum_mul]
  apply (norm_integral_le_integral_norm (fun z => ψ z • lift v z)).trans
  exact eq.ge.trans ((sum_over f hi (fun _ => norm_nonneg _) I).trans
    (Finset.sum_le_sum (fun z _ => hC z v)))

def test (hc : Continuous ψ) (hk : HasCompactSupport ψ) : Mode →L[ℝ] State :=
  (testLinear hc hk).mkContinuous (test_bound hc hk).choose (test_bound hc hk).choose_spec

theorem test_apply (hc : Continuous ψ) (hk : HasCompactSupport ψ) (v : Mode) :
    test hc hk v = ∫ z, ψ z • lift v z := rfl

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.test_bound
