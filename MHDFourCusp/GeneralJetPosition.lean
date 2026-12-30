import MHDFourCusp.GeneralJetAmplitude

/-!
# Leading state on the entrance to a strip

The first-order state at fixed initial label is the actual solution
of the full frozen system sampled on a straight characteristic. At
separation its other three projections vanish on a neighborhood of
the label. This permits the identification of both derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology Triple
open PlaneRays (Profile Background X α)
open PlaneFlow (Below)
open PlaneEquations (Point pulled)
open Interaction (graph)
open scoped ContDiff

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {φ : ℝ → State}
    {b τ D a ε : ℝ}

def linearChart (b : ℝ) (i : Family) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ + c b i • ContinuousLinearMap.fst ℝ ℝ ℝ)

theorem linearChart_apply (b : ℝ) (i : Family) (y : Point) :
    linearChart b i y = ray b i y.2 y.1 := rfl

theorem leading_source (h : PlaneProfile φ) (b : ℝ) (i : Family) :
    dir (1,0) (state b φ ∘ linearChart b i) = sourceU i ∘ free b φ i := by
  funext y
  rw [dir,fderiv_comp y ((state_smooth h b).differentiable (by simp) _)
    (linearChart b i).differentiableAt,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.fderiv,state_derivative h,Function.comp_apply,sourceU]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [linearChart_apply,free,label_apply,ray,zero_add,mul_one]
  rw [mul_comm]
  rfl

theorem primitive_U (hb : b ∈ fields) (h : PlaneProfile φ) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) (ht : 4*(|a|+D)/3 < τ) :
    Triple.integral (sourceU i ∘ free b φ i) τ a =
      Triple.trace (fun y => projection b φ i y • column i (background b)) a -
      Triple.trace φ a := by
  have h₁ := (state_smooth h b).comp (linearChart b i).contDiff
  have h₂ := (smooth_sources hb h i).2.2
  rw [Triple.fundamental h₁ h₂ (leading_source h b i),lift_trace h₁.contDiffAt,
    lift_trace h₁.contDiffAt]
  congr 1
  · apply trace_congr
    have hc : Continuous (fun x : ℝ => 4*(|x|+D)/3) := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const ht] with x hx
    exact separated_state hb hD hs i hx
  · apply trace_congr
    refine Eventually.of_forall fun x => ?_
    simp only [Function.comp_apply,linearChart_apply,ray,mul_zero,add_zero,state_initial hb h]

theorem initial_U (bg : Background T U b K) (hp : ∀ x, 0 < T x)
    (h : PlaneProfile φ) (h₀ : ∀ x, U (0,x) = data b φ ε x)
    (i : Family) (a : ℝ) :
    lift (0,1) (pulled U (X U i)) (0,a) =
      ((background b,0,0) : Triple State) + ε • Triple.trace φ a := by
  have hy : Below T (0,a) := ⟨le_rfl,hp a⟩
  have hs := (smooth_ray bg hy i
    (left_mem_Icc.mpr (show 0 ≤ (0:ℝ) from le_rfl))).self_of_nhds.2.2
  rw [(bg.initial i (hp a)).2.1] at hs
  have he : (fun y => pulled U (X U i) (0,y)) = data b φ ε := by
    funext y
    rw [pulled,Function.comp_apply,graph,(bg.initial i (hp y)).1,h₀]
  have hd : deriv (data b φ ε) = fun y => ε • deriv φ y :=
    funext fun y => (data_deriv h b ε y).deriv
  rw [lift_trace hs,he]
  simp only [Triple.trace,hd,deriv_const_smul',Prod.mk_add_mk,Prod.smul_mk,zero_add]
  rfl

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.primitive_U
