import MHDFourCusp.GeneralLabel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Differentiating the crossing integral on a common time interval

The space of profiles is not assumed finite dimensional. On each
bounded time interval, all label derivatives still depend jointly
continuously on the profile, the magnetic field and the label.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.General.LabelJets
open Filter MeasureTheory Set Topology
open scoped ContDiff

variable {A : Type*} [TopologicalSpace A] {F : A × ℝ → ℝ → ℝ} {T : ℝ}

private theorem integral_step (hF : LabelJets F) (hT : 0 ≤ T) (p : A) (x : ℝ) :
    HasDerivAt (fun y => ∫ s in (0:ℝ)..T, F (p,s) y)
      (∫ s in (0:ℝ)..T, deriv (F (p,s)) x) x := by
  have h₀ (y : ℝ) : Continuous fun s => F (p,s) y :=
    hF.joint.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have h₁ (y : ℝ) : Continuous fun s => deriv (F (p,s)) y :=
    hF.slope.joint.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have h₂ : Continuous fun z : ℝ × ℝ => deriv (F (p,z.1)) z.2 :=
    hF.slope.joint.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T) |>.prod (isCompact_closedBall x 1))
    |>.exists_bound_of_continuousOn h₂.continuousOn
  simp only [intervalIntegral.integral_of_le hT]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => F (p,s) y) (F' := fun y s => deriv (F (p,s)) y)
    (μ := volume.restrict (Ioc 0 T)) (x₀ := x) (bound := fun _ => C) zero_lt_one
    (Eventually.of_forall fun y => (h₀ y).aestronglyMeasurable)
    (h₀ x).integrableOn_Ioc (h₁ x).aestronglyMeasurable ?_
    continuous_const.integrableOn_Ioc ?_).2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs y hy
    exact hC (s,y) ⟨Ioc_subset_Icc_self hs,Metric.ball_subset_closedBall hy⟩
  · exact Eventually.of_forall fun s y _ => ((hF.1 (p,s)).differentiable (by simp) y).hasDerivAt

theorem integral_formula (hF : LabelJets F) (hT : 0 ≤ T) (p : A) (n : ℕ) :
    iteratedDeriv n (fun x => ∫ s in (0:ℝ)..T, F (p,s) x) =
      fun x => ∫ s in (0:ℝ)..T, iteratedDeriv n (F (p,s)) x := by
  induction n generalizing F with
  | zero => simp only [iteratedDeriv_zero]
  | succ n ih =>
    have hd : deriv (fun x => ∫ s in (0:ℝ)..T, F (p,s) x) =
        fun x => ∫ s in (0:ℝ)..T, deriv (F (p,s)) x :=
      funext fun x => (integral_step hF hT p x).deriv
    simp_rw [iteratedDeriv_succ',hd]
    exact ih hF.slope

theorem jets {G : A → ℝ → ℝ} (hF : LabelJets G) (n : ℕ) :
    LabelJets (fun z => iteratedDeriv n (G z)) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hF
  | succ n ih =>
    simp_rw [iteratedDeriv_succ]
    exact ih.slope

theorem integral (hF : LabelJets F) (hT : 0 ≤ T) :
    LabelJets (fun p x => ∫ s in (0:ℝ)..T, F (p,s) x) := by
  constructor
  · intro p
    refine contDiff_of_differentiable_iteratedDeriv ?_
    intro n _
    rw [integral_formula hF hT]
    exact fun x => (integral_step (hF.jets n) hT p x).differentiableAt
  · intro n
    simp_rw [integral_formula hF hT]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume)
      (f := fun z : A × ℝ => fun s => iteratedDeriv n (F (z.1,s)) z.2)
      ((hF.2 n).comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd))
      0 T

end MHDFourCusp.MHD.General.LabelJets
end
#print axioms MHDFourCusp.MHD.General.LabelJets.integral
