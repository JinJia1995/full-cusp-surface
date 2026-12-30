import MHDFourCusp.PlaneIntegral
import MHDFourCusp.InitialEmbedding
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Transverse averages and periodic primitives

In a transverse coordinate integrate one whole period, with the
base point as the translation parameter. The constant and linear
kernels give the mean and an antiderivative modulo the mean.
Every spatial word commutes with these operators. The argument
works with the other transverse coordinate as a parameter.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open Chain (directional mixed)
open PlaneFlow (average derivative_average parameterDerivative smooth_average)
open scoped ContDiff

def period : ℝ := 2 * Real.pi

theorem period_pos : 0 < period := mul_pos two_pos Real.pi_pos

def turn (j : Fin 2) : Space := period • spatialAxis j.succ

def ray (j : Fin 2) (z : Space) (s : ℝ) := z + s • turn j

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Space → E} {k : ℝ → ℝ} {j : Fin 2} {v : Space}

def sweep (j : Fin 2) (k : ℝ → ℝ) (f : Space → E) :=
  PlaneFlow.average (fun p : Space × ℝ => k p.2 • f (ray j p.1 p.2))

def mean (j : Fin 2) (f : Space → E) := sweep j (fun _ => 1) f

def primitive (j : Fin 2) (f : Space → E) := sweep j (fun t => t*period) f

theorem ray_diff (j : Fin 2) : ContDiff ℝ ∞ (fun p : Space × ℝ => ray j p.1 p.2) :=
  contDiff_fst.add (contDiff_snd.smul contDiff_const)

theorem sweep_smooth (j : Fin 2) (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (sweep j k f) := by
  have h : ContDiff ℝ ∞ (fun p : Space × ℝ => k p.2 • f (ray j p.1 p.2)) :=
    (hk.comp contDiff_snd).smul (hf.comp (ray_diff j))
  exact contDiff_infty.mpr fun n => smooth_average (contDiff_infty.mp h n)

theorem mean_smooth (j : Fin 2) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (mean j f) :=
  sweep_smooth j contDiff_const hf

theorem primitive_smooth (j : Fin 2) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (primitive j f) :=
  sweep_smooth j (contDiff_id.mul contDiff_const) hf

theorem sweep_periodic (j : Fin 2) (k : ℝ → ℝ) (hp : Function.Periodic f v) :
    Function.Periodic (sweep j k f) v := by
  intro z
  have shift (s : ℝ) : f (ray j (z+v) s) = f (ray j z s) := by
    rw [ray,ray,add_right_comm,hp]
  simp only [sweep,PlaneFlow.average,shift]

theorem mixed_periodic (α : List (Fin 3)) (hp : Function.Periodic f v) :
    Function.Periodic (mixed spatialAxis α f) v := by
  induction α generalizing f with
  | nil => exact hp
  | cons i α ih =>
    rw [Chain.mixed_cons]
    apply ih
    intro x
    rw [Chain.directional,Chain.directional,← fderiv_comp_add_right v,funext hp]

theorem sweep_derivative (j : Fin 2) (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f)
    (i : Fin 3) :
    Chain.directional spatialAxis i (sweep j k f) = sweep j k (Chain.directional spatialAxis i f) := by
  let H := fun p : Space × ℝ => k p.2 • f (ray j p.1 p.2)
  have h : ContDiff ℝ 1 H :=
    ((hk.comp contDiff_snd).smul (hf.comp (ray_diff j))).of_le (by simp)
  have ch : Continuous (parameterDerivative H) :=
    (h.continuous_fderiv le_rfl).clm_comp continuous_const
  funext z
  have ip : IntegrableOn (fun t => parameterDerivative H (z,t)) (Ioc 0 1) :=
    (ch.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
  have eq (t : ℝ) :
      parameterDerivative H (z,t) (spatialAxis i) =
        k t • Chain.directional spatialAxis i f (ray j z t) := by
    have a : HasFDerivAt (fun x => H (x,t)) (parameterDerivative H (z,t)) z := by
      exact ((h.differentiable le_rfl) (z,t)).hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const t z))
    have b : HasFDerivAt (fun x => H (x,t)) (k t • fderiv ℝ f (ray j z t)) z := by
      exact (((hf.differentiable (by simp)) (ray j z t)).hasFDerivAt.comp z
        ((hasFDerivAt_id (𝕜 := ℝ) z).add_const (t • turn j))).const_smul (k t)
    rw [a.unique b]
    rfl
  change fderiv ℝ (PlaneFlow.average H) z (spatialAxis i) = _
  rw [(derivative_average h z).fderiv]
  simp only [sweep,PlaneFlow.average,intervalIntegral.integral_of_le zero_le_one,
    ContinuousLinearMap.integral_apply ip,eq]

theorem mixed_sweep (j : Fin 2) (hk : ContDiff ℝ ∞ k) (hf : ContDiff ℝ ∞ f)
    (α : List (Fin 3)) :
    mixed spatialAxis α (sweep j k f) = sweep j k (mixed spatialAxis α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    rw [Chain.mixed_cons,sweep_derivative j hk hf,Chain.mixed_cons]
    exact ih ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const)

theorem mean_apply (j : Fin 2) (f : Space → E) (z : Space) :
    mean j f z = ∫ s in (0:ℝ)..1, f (ray j z s) := by
  simp only [mean,sweep,PlaneFlow.average,one_smul]

theorem along (j : Fin 2) (hf : ContDiff ℝ ∞ f) (z : Space) (t : ℝ) :
    HasDerivAt (fun s => f (ray j z s))
      (period • Chain.directional spatialAxis j.succ f (ray j z t)) t := by
  have d : HasDerivAt (ray j z) (turn j) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (turn j)).const_add z
  have h := ((hf.differentiable (by simp)) (ray j z t)).hasFDerivAt.comp_hasDerivAt t d
  rw [turn,map_smul] at h
  exact h

variable [CompleteSpace E]

theorem mean_derivative_zero (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (turn j))
    (z : Space) : mean j (Chain.directional spatialAxis j.succ f) z = 0 := by
  have hc : Continuous (fun s => period • Chain.directional spatialAxis j.succ f (ray j z s)) :=
    continuous_const.smul (((contDiff_infty_iff_fderiv.mp hf).2.continuous.clm_apply
      continuous_const).comp (continuous_const.add (continuous_id.smul continuous_const)))
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => along j hf z s) (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_smul,← mean_apply] at eq
  have zero : period • mean j (Chain.directional spatialAxis j.succ f) z = 0 := by
    simpa only [ray,one_smul,zero_smul,add_zero,hp z,sub_self] using eq
  exact (smul_eq_zero.mp zero).resolve_left period_pos.ne'

theorem primitive_derivative (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f (turn j))
    (z : Space) :
    Chain.directional spatialAxis j.succ (primitive j f) z = f z - mean j f z := by
  let v := Chain.directional spatialAxis j.succ f
  have hv : Continuous v :=
    (contDiff_infty_iff_fderiv.mp hf).2.continuous.clm_apply continuous_const
  have hr : Continuous (ray j z) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ha : Continuous (fun s => (s*period) • v (ray j z s)) :=
    (continuous_id.mul continuous_const).smul (hv.comp hr)
  have hb : Continuous (fun t => f (ray j z t)) := hf.continuous.comp hr
  have d (t : ℝ) : HasDerivAt (fun s => s • f (ray j z s))
      ((t*period) • v (ray j z t) + f (ray j z t)) t := by
    simpa only [v,one_smul,smul_smul,add_comm] using (hasDerivAt_id' t).smul (along j hf z t)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => d s) ((ha.add hb).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (ha.intervalIntegrable 0 1) (hb.intervalIntegrable 0 1)] at eq
  rw [primitive,sweep_derivative (k := fun t => t*period) j (contDiff_id.mul contDiff_const) hf]
  apply eq_sub_iff_add_eq.mpr
  simpa only [mean,sweep,PlaneFlow.average,one_smul,zero_smul,ray,add_zero,hp z,sub_zero,
    v,Function.comp_apply] using eq

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.mixed_sweep
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.mean_derivative_zero
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.primitive_derivative
