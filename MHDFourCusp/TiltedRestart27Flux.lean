import MHDFourCusp.TiltedRestart27MeanMass
import MHDFourCusp.RestartSeed

/-!
# The longitudinal magnetic flux and its transverse primitive

The longitudinal magnetic component of an L², periodic and solenoidal
perturbation has vanishing transverse mean. This follows from the
constraint on the entire cylinder. No compact support, vanishing flux
hypothesis, or omitted magnetic component is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open Chain (directional mixed)
open GraphStep (Periods)
open Divergence (datumDiv)
open scoped ContDiff

variable {ξ : Space → State} {N : ℕ}

theorem word_sq (ξ : Space → State) (z : Space) {α : List (Fin 3)} (h : α.length ≤ N) :
    ‖cylinderJet α ξ z‖^2 ≤ datumDensity N ξ z := by
  let i : Orders N := ⟨⟨α.length,Nat.lt_succ_of_le h⟩,α.get⟩
  have q := Finset.single_le_sum (s := Finset.univ)
    (f := fun j : Orders N => ‖cylinderJet (List.ofFn j.2) ξ z‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  simpa only [i,List.ofFn_get,datumDensity] using q

theorem word_mass (smooth : ContDiff ℝ ∞ ξ) (mass : IntegrableOn (datumDensity N ξ) cylinder)
    {α : List (Fin 3)} (h : α.length ≤ N) :
    IntegrableOn (fun z => ‖cylinderJet α ξ z‖^2) cylinder ∧
    (∫ z in cylinder, ‖cylinderJet α ξ z‖^2) ≤ datumEnergy N ξ :=
  squeeze ((Cusp.Embedding.mixed_smooth spatialAxis α smooth).continuous.norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) mass (fun z _ => word_sq ξ z h)

def component (i : Fin 3) (ξ : Space → State) : Space → ℝ := coord (mag i) ∘ ξ

theorem component_smooth (i : Fin 3) (h : ContDiff ℝ ∞ ξ) : ContDiff ℝ ∞ (component i ξ) :=
  (coord (mag i)).contDiff.comp h

theorem component_periodic (i : Fin 3) (h : Periods ξ) (j : Fin 2) :
    Function.Periodic (component i ξ) (turn j) := by
  intro z
  have e : ξ (z+turn j) = ξ z := h j z
  rw [component,Function.comp_apply,e]
  rfl

theorem component_derivative (h : ContDiff ℝ ∞ ξ) (i k : Fin 3) (z : Space) :
    Chain.directional spatialAxis k (component i ξ) z = fderiv ℝ ξ z (spatialAxis k) (mag i) :=
  DFunLike.congr_fun ((coord (mag i)).hasFDerivAt.comp z
    ((h.differentiable (by simp)) z).hasFDerivAt).fderiv _

theorem components_div (h : ContDiff ℝ ∞ ξ) (z : Space) :
    datumDiv ξ z =
      Chain.directional spatialAxis 0 (component 0 ξ) z +
      Chain.directional spatialAxis 1 (component 1 ξ) z +
      Chain.directional spatialAxis 2 (component 2 ξ) z := by
  simp only [datumDiv,Fin.sum_univ_three,component_derivative h,spatialAxis]

theorem component_mass (h : ContDiff ℝ ∞ ξ) (mass : IntegrableOn (datumDensity N ξ) cylinder)
    (i : Fin 3) : IntegrableOn (fun z => ‖component i ξ z‖^2) cylinder := by
  have m : IntegrableOn (fun z => ‖ξ z‖^2) cylinder :=
    (word_mass h mass (α := []) (by simp)).1
  refine (squeeze ((component_smooth i h).continuous.norm.pow 2).continuousOn
    (fun _ _ => sq_nonneg _) (m.const_mul (‖coord (mag i)‖^2)) ?_).1
  intro z _
  exact (pow_le_pow_left₀ (norm_nonneg _) ((coord (mag i)).le_opNorm (ξ z)) 2).trans_eq
    (mul_pow _ _ _)

private theorem mean_add {f g : Space → ℝ} (j : Fin 2) (hf : Continuous f) (hg : Continuous g) :
    mean j (f+g) = mean j f + mean j g := by
  funext z
  have hr : Continuous (ray j z) := continuous_const.add (continuous_id.smul continuous_const)
  rw [Pi.add_apply,mean_apply,mean_apply,mean_apply]
  exact intervalIntegral.integral_add ((hf.comp hr).intervalIntegrable _ _)
    ((hg.comp hr).intervalIntegrable _ _)

private theorem mean_zero (j : Fin 2) : mean j (0 : Space → ℝ) = 0 := by
  funext z
  simp [mean_apply]

theorem mean_step (j : Fin 2) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Chain.directional spatialAxis i (mean j f) = mean j (Chain.directional spatialAxis i f) :=
  sweep_derivative j contDiff_const hf i

private theorem mean_cancel {f : Space → ℝ} {j : Fin 2}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (turn j)) :
    mean j (Chain.directional spatialAxis j.succ f) = 0 :=
  funext fun z => mean_derivative_zero hf hp z

private theorem double_flux_derivative (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (div : ∀ z, datumDiv ξ z = 0) :
    ∀ i : Fin 3, Chain.directional spatialAxis i (mean 1 (mean 0 (component 0 ξ))) = 0 := by
  let b := component 0 ξ
  let u := component 1 ξ
  let v := component 2 ξ
  have hb : ContDiff ℝ ∞ b := component_smooth 0 smooth
  have hu : ContDiff ℝ ∞ u := component_smooth 1 smooth
  have hv : ContDiff ℝ ∞ v := component_smooth 2 smooth
  have dc {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
      Continuous (Chain.directional spatialAxis i f) :=
    (contDiff_infty_iff_fderiv.mp hf).2.continuous.clm_apply continuous_const
  have hz : Chain.directional spatialAxis 0 b + Chain.directional spatialAxis 1 u +
      Chain.directional spatialAxis 2 v = 0 :=
    funext fun z => (components_div smooth z).symm.trans (div z)
  have split := congrArg (mean 0) hz
  have u₀ : mean 0 (Chain.directional spatialAxis 1 u) = 0 :=
    mean_cancel (j := 0) hu (component_periodic 1 loop 0)
  rw [mean_zero,mean_add 0 (f := Chain.directional spatialAxis 0 b + Chain.directional spatialAxis 1 u)
      ((dc hb 0).add (dc hu 1)) (dc hv 2),
    mean_add 0 (dc hb 0) (dc hu 1),u₀,add_zero,← mean_step 0 hb,← mean_step 0 hv] at split
  have v₁ : mean 1 (Chain.directional spatialAxis 2 (mean 0 v)) = 0 :=
    mean_cancel (j := 1) (mean_smooth 0 hv)
      (sweep_periodic _ _ (component_periodic 2 loop 1))
  have zero := congrArg (mean 1) split
  rw [mean_zero,mean_add 1 (dc (mean_smooth 0 hb) 0) (dc (mean_smooth 0 hv) 2),
    v₁,add_zero] at zero
  intro i
  fin_cases i
  · exact (mean_step 1 (mean_smooth 0 hb) 0).trans zero
  · have b₀ : mean 0 (Chain.directional spatialAxis 1 b) = 0 :=
      mean_cancel (j := 0) hb (component_periodic 0 loop 0)
    change Chain.directional spatialAxis 1 (mean 1 (mean 0 b)) = _
    rw [mean_step 1 (mean_smooth 0 hb),mean_step 0 hb,b₀,mean_zero]
  · exact (mean_step 1 (mean_smooth 0 hb) 2).trans
      (mean_cancel (j := 1) (mean_smooth 0 hb)
        (sweep_periodic _ _ (component_periodic 0 loop 1)))

theorem flux_zero (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (div : ∀ z, datumDiv ξ z = 0) (mass : IntegrableOn (datumDensity N ξ) cylinder) :
    mean 1 (mean 0 (component 0 ξ)) = 0 := by
  let b := component 0 ξ
  let F := mean 1 (mean 0 b)
  have hb : ContDiff ℝ ∞ b := component_smooth 0 smooth
  have hs : ContDiff ℝ ∞ F := mean_smooth 1 (mean_smooth 0 hb)
  have grad (z) : fderiv ℝ F z = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : (∑ i : Fin 3, x i • spatialAxis i) = x := by
      funext j
      simp [Finset.sum_apply,spatialAxis,Pi.single_apply,mul_ite]
    rw [← hx,map_sum]
    refine Finset.sum_eq_zero ?_
    intro i _
    have hi : fderiv ℝ F z (spatialAxis i) = 0 :=
      congrFun (double_flux_derivative smooth loop div i) z
    rw [map_smul,hi,smul_zero]
  have fixed := is_const_of_fderiv_eq_zero (hs.differentiable (by simp)) grad
  have hk : ∀ t ∈ Icc (0:ℝ) 1, |(fun _ : ℝ => (1:ℝ)) t| ≤ 1 := by simp
  have m₀ : IntegrableOn (fun z => ‖mean 0 b z‖^2) cylinder :=
    (sweep_mass hb (component_periodic 0 loop 0) (component_mass smooth mass 0)
      contDiff_const hk).1
  have m : IntegrableOn (fun z => ‖F z‖^2) cylinder :=
    (sweep_mass (j := 1) (mean_smooth 0 hb)
      (sweep_periodic _ _ (component_periodic 0 loop 1)) m₀ contDiff_const hk).1
  funext z
  apply constant_zero
  simpa only [Real.norm_eq_abs,sq_abs,show (fun y => F y^2) = fun _ => F z^2 from
    funext fun y => congrArg (fun a : ℝ => a^2) (fixed y z)] using m

def put (i : Fin 3) : ℝ →L[ℝ] State :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (mag i) 1)

def first (ξ : Space → State) := primitive 0 (component 0 ξ)

def second (ξ : Space → State) := primitive 1 (mean 0 (component 0 ξ))

def repair (ξ : Space → State) := (put 1 ∘ first ξ) + (put 2 ∘ second ξ)

theorem repair_smooth (smooth : ContDiff ℝ ∞ ξ) : ContDiff ℝ ∞ (repair ξ) :=
  ((put 1).contDiff.comp (primitive_smooth 0 (component_smooth 0 smooth))).add
    ((put 2).contDiff.comp (primitive_smooth 1 (mean_smooth 0 (component_smooth 0 smooth))))

theorem repair_periods (hp : Periods ξ) : Periods (repair ξ) := by
  intro j z
  have p : Function.Periodic (first ξ) (turn j) :=
    sweep_periodic 0 (fun t => t*period) (component_periodic 0 hp j)
  have q : Function.Periodic (second ξ) (turn j) :=
    sweep_periodic 1 (fun t => t*period) (sweep_periodic 0 (fun _ => 1) (component_periodic 0 hp j))
  change repair ξ (z+turn j) = _
  simp only [repair,Pi.add_apply,Function.comp_apply,p z,q z]

theorem repair_axis (ξ : Space → State) : component 0 (repair ξ) = 0 := by
  funext z
  simp [component,repair,put,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single_apply,mag]

theorem repair_div (smooth : ContDiff ℝ ∞ ξ) (loop : Periods ξ)
    (div : ∀ z, datumDiv ξ z = 0) (mass : IntegrableOn (datumDensity N ξ) cylinder) (z : Space) :
    datumDiv (repair ξ) z = ξ z (mag 0) := by
  have a : component 1 (repair ξ) = first ξ := by
    funext x
    simp [component,repair,put,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single_apply,mag]
  have b : component 2 (repair ξ) = second ξ := by
    funext x
    simp [component,repair,put,PiLp.add_apply,PiLp.smul_apply,EuclideanSpace.single_apply,mag]
  have dh : Chain.directional spatialAxis 0 (0 : Space → ℝ) = 0 := by
    funext x
    simp [Chain.directional]
  have h := component_smooth 0 smooth
  rw [components_div (repair_smooth smooth),repair_axis,a,b,dh,Pi.zero_apply,zero_add,first,second]
  have HA : Chain.directional spatialAxis 1 (primitive 0 (component 0 ξ)) z =
      component 0 ξ z - mean 0 (component 0 ξ) z :=
    primitive_derivative h (component_periodic 0 loop 0) z
  have HB : Chain.directional spatialAxis 2 (primitive 1 (mean 0 (component 0 ξ))) z =
      mean 0 (component 0 ξ) z - mean 1 (mean 0 (component 0 ξ)) z :=
    primitive_derivative (j := 1) (mean_smooth 0 h)
      (sweep_periodic _ _ (component_periodic 0 loop 1)) z
  rw [HA,HB,flux_zero smooth loop div mass,Pi.zero_apply,sub_zero,sub_add_cancel]
  rfl

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.flux_zero
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.repair_div
