import MHDFourCusp.GeneralJetEvolution
import MHDFourCusp.GeneralJetIntegral

/-!
# Exact identification of the frozen jet integral

At the separation section the pairwise integral is exhausted. The
spacing integral is evaluated on a neighborhood of the label, so
the same identity holds after taking both label derivatives.
-/

set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace MHDFourCusp.MHD.General
open Filter Topology Set MeasureTheory Triple
open PlaneEquations (Point Scalar)
open scoped ContDiff Interval

namespace Triple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t a : ℝ} {g : Scalar}

theorem trace_congr {f g : ℝ → E} (he : f =ᶠ[𝓝 a] g) : trace f a = trace g a :=
  Prod.ext he.eq_of_nhds (Prod.ext he.deriv_eq (he.deriv.deriv_eq))

theorem jets_line (hg : ContDiff ℝ ∞ g) : LabelJets (fun t => fun a => g (t,a)) := by
  have he (n : ℕ) : ContDiff ℝ ∞ (fun z : Point => iteratedDeriv n (fun a => g (z.1,a)) z.2) := by
    induction n with
    | zero => simpa only [iteratedDeriv_zero,Prod.mk.eta] using hg
    | succ n ih =>
      let F := fun z : Point => iteratedDeriv n (fun a => g (z.1,a)) z.2
      have hF : ContDiff ℝ ∞ F := ih
      have hd : ContDiff ℝ ∞ (dir (0,1) F) := contDiff_iff_contDiffAt.mpr
        fun _ => dir_smooth _ hF.contDiffAt
      have hh : (fun z : Point => iteratedDeriv (n+1) (fun a => g (z.1,a)) z.2) =
          dir (0,1) F := by
        funext z
        rw [iteratedDeriv_succ]
        exact ((hF.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
          ((hasDerivAt_const _ z.1).prodMk (hasDerivAt_id' z.2))).deriv
      rw [hh]
      exact hd
  exact ⟨fun _ => hg.comp (contDiff_const.prodMk contDiff_id),fun n => (he n).continuous⟩

theorem integral_trace (hg : ContDiff ℝ ∞ g) (ht : 0 ≤ t) (a : ℝ) :
    integral g t a = trace (fun x => ∫ s in (0:ℝ)..t, g (s,x)) a := by
  let f := fun p : Unit × ℝ => fun x => g (p.2,x)
  have hf : LabelJets f := (jets_line hg).param continuous_snd
  have hi := integrable hg t a
  have hd (k : ℕ) := congrFun (hf.integral_formula ht () k) a
  have h₁ := hd 1
  have h₂ := hd 2
  simp only [f,iteratedDeriv_succ,iteratedDeriv_zero] at h₁ h₂
  let π₀ : Triple ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _
  let π₁ : Triple ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd _ _ _)
  let π₂ : Triple ℝ →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd _ _ _)
  have he (π : Triple ℝ →L[ℝ] ℝ) :
      π (integral g t a) = ∫ s in (0:ℝ)..t, π (trace (fun x => g (s,x)) a) := by
    rw [integral,← π.intervalIntegral_comp_comm hi]
    refine intervalIntegral.integral_congr fun s _ => ?_
    exact congrArg π (lift_trace hg.contDiffAt)
  exact Prod.ext (he π₀) (Prod.ext ((he π₁).trans h₁.symm) ((he π₂).trans h₂.symm))

end Triple

variable {b D t a : ℝ} {φ : ℝ → State}

theorem primitive_J (hb : b ∈ fields) (h : PlaneProfile φ) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) (ht : 4*(|a|+D)/3 < t) :
    Triple.integral (sourceJ i ∘ free b φ i) t a =
      Triple.trace (fun x => t * compression (background b) φ i x + B b φ i x) a := by
  have ht' : 0 ≤ t := (show 0 ≤ 4*(|a|+D)/3 by positivity).trans ht.le
  rw [integral_trace (smooth_sources hb h i).2.1 ht']
  apply trace_congr
  have hc : Continuous (fun x : ℝ => 4*(|x|+D)/3) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_lt continuousAt_const ht] with x hx
  simp only [Function.comp_apply,free_J]
  exact spacing_integral hb h hD hs i x hx

theorem primitive_V (hb : b ∈ fields) (h : PlaneProfile φ) (hD : 0 ≤ D)
    (hs : ∀ x, D < |x| → φ x = 0) (i : Family) (ht : 8*D/3 ≤ t) (a : ℝ) :
    Triple.integral (sourceV i ∘ free b φ i) t a =
      Triple.trace (fun x => V₂ b φ i x - initialShift b φ i x) a := by
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  rw [integral_trace (smooth_sources hb h i).1 ht']
  apply trace_congr
  refine Eventually.of_forall fun x => ?_
  simp only [Function.comp_apply,free_v]
  exact eq_sub_of_add_eq' (amplitude_integral hb h hD hs i x ht)

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.primitive_V
#print axioms MHDFourCusp.MHD.General.primitive_J
