import MHDFourCusp.GeneralCoefficients

/-!
# Normalized physical sources on the fixed interval

The equations use one physical state U and its genuine longitudinal
derivative. Only the input waves are divided by ε. The amplitude,
spacing and state equations carry respectively two, one and one
explicit powers of ε.
-/

set_option autoImplicit false
set_option maxHeartbeats 490000
noncomputable section
namespace MHDFourCusp.MHD.General
open PlaneEquations (Point)
open Interaction (graph spacing)
open PlaneEquations (amplitude pair speedDerivative pulled Scalar Field SolutionAt CharacteristicAt)
open scoped ContDiff

abbrev Variables := ℝ × State × (Family → ℝ)

def nonlinear (U : Field) (X : Scalar) (ε : ℝ) (q : Point) : Variables :=
  (spacing X q,pulled U X q,fun j => PlaneEquations.wave U j (graph X q) / ε)

def free (b : ℝ) (φ : ℝ → State) (i : Family) (q : Point) : Variables :=
  (1,background b,fun j => wave b φ j (ray b i q.2 q.1))

def sourceV (i : Family) (z : Variables) :=
  z.1 * ∑ j, ∑ k with j < k, pair i z.2.1 j k * z.2.2 j * z.2.2 k

def sourceJ (i : Family) (z : Variables) :=
  z.1 * ∑ j, speedDerivative i z.2.1 j * z.2.2 j

def sourceU (i : Family) (z : Variables) : State :=
  ∑ j, ((eigenvalue i z.2.1 - eigenvalue j z.2.1) * z.2.2 j) • column j z.2.1

theorem source_smooth (i : Family) {z : Variables} (hz : z.2.1 ∈ oblique) :
    ContDiffAt ℝ ∞ (sourceV i) z ∧ ContDiffAt ℝ ∞ (sourceJ i) z ∧
    ContDiffAt ℝ ∞ (sourceU i) z := by
  have hv : ContDiffAt ℝ ∞ (fun y : Variables => y.2.1) z := contDiffAt_snd.fst
  have hw (j : Family) : ContDiffAt ℝ ∞ (fun y : Variables => y.2.2 j) z :=
    (contDiffAt_pi.mp contDiffAt_snd.snd) j
  refine ⟨?_,?_,?_⟩
  · unfold sourceV
    refine contDiffAt_fst.mul (ContDiffAt.sum fun j _ => ContDiffAt.sum fun k _ => ?_)
    exact (((PlaneEquations.pair_smooth i j k hz).comp z hv).mul (hw j)).mul (hw k)
  · unfold sourceJ
    refine contDiffAt_fst.mul (ContDiffAt.sum fun j _ => ?_)
    exact ((PlaneEquations.speedDerivative_smooth i j hz).comp z hv).mul (hw j)
  · unfold sourceU
    refine ContDiffAt.sum fun j _ => ?_
    exact ((((eigenvalue_smooth i hz).sub (eigenvalue_smooth j hz)).comp z hv).mul
      (hw j)).smul ((column_smooth j hz).comp z hv)

variable {b ε : ℝ} {U : Field} {X : Scalar} {q : Point} {i : Family}

theorem rate_v (hu : SolutionAt b U (graph X q)) (hx : CharacteristicAt i U X q)
    (he : ε ≠ 0) :
    fderiv ℝ (amplitude i U X) q (1,0) = ε^2 * sourceV i (nonlinear U X ε q) := by
  have h := Interaction.weighted_transport (w := PlaneEquations.wave U i) hx.smooth
    ((hu.speed_diff i).comp _ hu.diff)
    (Interaction.component_differentiable hu.smooth (hu.row_diff i) (0,1)) hx.flow
  simp only [Function.comp_apply] at h
  rw [hu.conservation i] at h
  refine h.trans ?_
  simp only [sourceV,nonlinear,pulled,Function.comp_apply]
  rw [mul_left_comm (ε^2)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  field_simp
  ring

theorem rate_J (hu : SolutionAt b U (graph X q)) (hx : CharacteristicAt i U X q)
    (he : ε ≠ 0) :
    fderiv ℝ (spacing X) q (1,0) = ε * sourceJ i (nonlinear U X ε q) := by
  rw [Interaction.spacing_derivative hx.smooth ((hu.speed_diff i).comp _ hu.diff) hx.flow,
    fderiv_comp _ (hu.speed_diff i) hu.diff,ContinuousLinearMap.comp_apply,
    hu.decomposition,map_sum]
  simp only [sourceJ,nonlinear,pulled,Function.comp_apply,map_smul,smul_eq_mul]
  rw [mul_left_comm ε]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold speedDerivative
  field_simp
  ring

theorem rate_U (hu : SolutionAt b U (graph X q)) (hx : CharacteristicAt i U X q)
    (he : ε ≠ 0) :
    fderiv ℝ (pulled U X) q (1,0) = ε • sourceU i (nonlinear U X ε q) := by
  rw [(hx.state hu).1,sourceU,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [nonlinear,smul_smul]
  by_cases h : j = i
  · subst j
    simp
  rw [PlaneEquations.weak_eq h]
  congr 1
  simp only [Function.comp_apply]
  field_simp

theorem free_v (b : ℝ) (φ : ℝ → State) (i : Family) (q : Point) :
    sourceV i (free b φ i q) = amplitudeSource b φ i q.2 q.1 := by
  simp only [sourceV,free,amplitudeSource,overlap,one_mul,mul_assoc]

theorem free_J (b : ℝ) (φ : ℝ → State) (i : Family) (q : Point) :
    sourceJ i (free b φ i q) = spacingSource b φ i q.2 q.1 := by
  simp only [sourceJ,free,spacingSource,one_mul]

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.rate_v
#print axioms MHDFourCusp.MHD.General.rate_J
#print axioms MHDFourCusp.MHD.General.rate_U
