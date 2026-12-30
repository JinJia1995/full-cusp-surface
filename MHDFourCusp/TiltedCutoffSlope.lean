import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Tactic.Linarith

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators Topology

namespace MHDFourCusp.TiltedCutoff
abbrev Space := Fin 3 → ℝ
def e (j : Fin 3) : Space := Pi.single j 1
def axis : Space →L[ℝ] ℝ := ContinuousLinearMap.proj 0
def g (R : Space → ℝ) (x : Space) (j : Fin 3) := fderiv ℝ R x (e j)
def localized (a : ℝ) (χ : ℝ → ℝ) (h : Space → ℝ) (x : Space) :=
  a + χ (axis x) * h x

theorem derivative (a : ℝ) (χ : ℝ → ℝ) (h : Space → ℝ)
    (x : Space) (j : Fin 3) (hχ : DifferentiableAt ℝ χ (axis x))
    (hh : DifferentiableAt ℝ h x) :
    g (localized a χ h) x j =
      χ (axis x) * g h x j + h x * deriv χ (axis x) * (if j = 0 then 1 else 0) := by
  have hc := hχ.hasDerivAt.hasFDerivAt.comp x axis.hasFDerivAt
  have ht := (hc.mul hh.hasFDerivAt).const_add a
  have he := DFunLike.congr_fun ht.fderiv (e j)
  change fderiv ℝ (localized a χ h) x (e j) = _ at he
  rw [g,he]
  have hcoord : axis (e j) = (if j = 0 then 1 else 0) := by
    simp [axis,e,Pi.single_apply,eq_comm]
  simp [hcoord, g, mul_left_comm, mul_comm]

theorem slope (a : ℝ) (χ : ℝ → ℝ) (h : Space → ℝ) (x : Space)
    (hχ : DifferentiableAt ℝ χ (axis x)) (hh : DifferentiableAt ℝ h x)
    (hχ₀ : 0 ≤ χ (axis x)) (hχ₁ : χ (axis x) ≤ 1) :
    (∑ j, |g (localized a χ h) x j|) ≤
      (∑ j, |g h x j|) + |h x| * |deriv χ (axis x)| := by
  calc
    _ ≤ ∑ j, (χ (axis x) * |g h x j| +
        (|h x| * |deriv χ (axis x)|) * (if j = 0 then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [derivative a χ h x j hχ hh]
      refine (abs_add_le _ _).trans_eq ?_
      by_cases e : j = 0 <;> simp [e, abs_mul, abs_of_nonneg hχ₀]
    _ = χ (axis x) * (∑ j, |g h x j|) +
        (|h x| * |deriv χ (axis x)|) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ _ := add_le_add_right
      (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => abs_nonneg _) hχ₁) _
/-- The localized graph is constant as a germ outside the support.
In particular its contribution to the augmented initial data is zero there. -/
theorem grad_outside (a : ℝ) (χ : ℝ → ℝ) (h : Space → ℝ) (L : ℝ)
    (hχ : ∀ y, L < |y| → χ y = 0) {x : Space} (hx : L < |axis x|) (j : Fin 3) :
    g (localized a χ h) x j = 0 := by
  have hC : Continuous (fun y : Space => |axis y|) := axis.continuous.abs
  have hE : localized a χ h =ᶠ[nhds x] (fun _ => a) := by
    filter_upwards [(isOpen_lt continuous_const hC).mem_nhds hx] with w hw
    simp [localized,hχ _ hw]
  rw [g,hE.fderiv_eq,fderiv_const]
  rfl

/-- A normal-only cutoff preserves each transverse period of the relative graph. -/
theorem periodic (a : ℝ) (χ : ℝ → ℝ) (h : Space → ℝ) {v : Space}
    (hv : axis v = 0) (hh : Function.Periodic h v) :
    Function.Periodic (localized a χ h) v := by
  intro x
  simp [localized,map_add,hv,hh x]

/-- A physical cone shrinks in the straightened clock without differentiating
a causal path. This is a two-point consequence of the spacelike slope cap. -/
theorem cone_clock (t t' R R' d : ℝ)
    (hcone : d ≤ (7/4) * (t-t')) (hgraph : R-R' ≤ (9/16)*d) :
    (t-t')/64 ≤ (t-R)-(t'-R') ∧ d ≤ 112*((t-R)-(t'-R')) := by
  constructor <;> linarith only [hcone,hgraph]

end MHDFourCusp.TiltedCutoff
#print axioms MHDFourCusp.TiltedCutoff.slope
#print axioms MHDFourCusp.TiltedCutoff.grad_outside
#print axioms MHDFourCusp.TiltedCutoff.periodic
#print axioms MHDFourCusp.TiltedCutoff.cone_clock
