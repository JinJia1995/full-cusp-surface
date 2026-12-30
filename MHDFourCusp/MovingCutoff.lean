import MHDFourCusp.TimeDamping

/-!
# A finite cone in the two longitudinal directions

The cutoffs shrink at speed two. Their derivatives have the good
sign for every current with longitudinal flux at most twice its
density in absolute value. Thus localization requires no assumption
on the longitudinal support of the perturbed data.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy
open PressureRows (HasD D)
open Real Set Filter Topology
open scoped ContDiff

theorem monotone_cut (x : ℝ) : 0 ≤ deriv smoothTransition x := by
  have glue (y : ℝ) : HasDerivAt expNegInvGlue ((y⁻¹)^2 * expNegInvGlue y) y := by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have hd := (glue x).div ((glue x).add ((glue (1-x)).comp x
    ((hasDerivAt_id' x).const_sub 1))) (smoothTransition.pos_denom x).ne'
  change 0 ≤ deriv (fun y => expNegInvGlue y /
    (expNegInvGlue y + expNegInvGlue (1-y))) x
  erw [hd.deriv]
  apply div_nonneg _ (sq_nonneg _)
  have h := expNegInvGlue.nonneg x
  have h' := expNegInvGlue.nonneg (1-x)
  change 0 ≤ x⁻¹ ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1-x)) -
    expNegInvGlue x * (x⁻¹^2 * expNegInvGlue x + (1-x)⁻¹^2 * expNegInvGlue (1-x) * -1)
  rw [show x⁻¹ ^ 2 * expNegInvGlue x * (expNegInvGlue x + expNegInvGlue (1-x)) -
    expNegInvGlue x * (x⁻¹^2 * expNegInvGlue x + (1-x)⁻¹^2 * expNegInvGlue (1-x) * -1) =
    (x⁻¹^2 + (1-x)⁻¹^2) * expNegInvGlue x * expNegInvGlue (1-x) by ring]
  positivity

theorem transition : ContDiff ℝ 1 smoothTransition :=
  Real.smoothTransition.contDiff (n := 1)

def side (H σ : ℝ) (x : Point) := H - 2 * clock x + σ * axis x
def trim (H σ : ℝ) (F : Flux) : Flux :=
  fun j x => smoothTransition (side H σ x) * F j x
def cone (H : ℝ) (F : Flux) := trim H (-1) (trim H 1 F)

variable {F : Flux} {x : Point} {b : Box} {H σ : ℝ}

theorem trim_smooth (H σ : ℝ) (hf : ∀ j, ContDiffAt ℝ 1 (F j) x) (j) :
    ContDiffAt ℝ 1 (trim H σ F j) x := by
  have h : ContDiff ℝ 1 (side H σ) := (contDiff_const.sub
    (contDiff_const.mul clock.contDiff)).add (contDiff_const.mul axis.contDiff)
  exact (transition.comp h).contDiffAt.mul (hf j)

theorem trim_periodic (H σ : ℝ) (hp : ∀ i, Function.Periodic (F (.y i)) (b.shift i))
    (i : Fin 2) : Function.Periodic (trim H σ F (.y i)) (b.shift i) := by
  intro x
  have hc : clock (b.shift i) = 0 := by simp [Box.shift]
  have ha : axis (b.shift i) = 0 := by simp [Box.shift]
  simp only [trim,side,map_add,hc,ha,add_zero,hp i x]

theorem side_D (H σ : ℝ) (x v : Point) :
    HasD x v (side H σ) (-2 * clock v + σ * axis v) := by
  refine (((HasD.const x v H).sub (mulD (HasD.const x v 2) (lin x v clock))).add
    (mulD (HasD.const x v σ) (lin x v axis))).change ?_
  ring

theorem trim_diagonal (H σ : ℝ) (hf : ∀ j, DifferentiableAt ℝ (F j) x) (j : Dir) :
    diagonal (trim H σ F) j x =
      (-2 * clock (vec j) + σ * axis (vec j)) * deriv smoothTransition (side H σ x) * F j x
      + smoothTransition (side H σ x) * diagonal F j x := by
  have h := chainD (side_D H σ x (vec j)) (transition.differentiable (by decide) _)
  exact (mulD h (HasD.eval (hf j) (vec j))).value

theorem trim_div (H σ : ℝ) (hf : ∀ j, DifferentiableAt ℝ (F j) x) :
    totalDiv (trim H σ F) x =
      deriv smoothTransition (side H σ x) * (σ * F .a x - 2 * F .t x)
      + smoothTransition (side H σ x) * totalDiv F x := by
  simp only [totalDiv,spaceDiv,trim_diagonal H σ hf,clock_t,clock_a,clock_y,
    axis_t,axis_a,axis_y,mul_zero,zero_add,zero_mul,← Finset.mul_sum]
  ring

def Causal (F : Flux) (x : Point) := |F .a x| ≤ 2 * F .t x

theorem causal_mul {u : ℝ} (hu : 0 ≤ u) (h : Causal F x) :
    |u * F .a x| ≤ 2 * (u * F .t x) := by
  rw [abs_mul,abs_of_nonneg hu,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h hu

theorem trim_nonpos (H : ℝ) (hs : |σ| ≤ 1)
    (hf : ∀ j, DifferentiableAt ℝ (F j) x) (hc : Causal F x) (hd : totalDiv F x ≤ 0) :
    totalDiv (trim H σ F) x ≤ 0 := by
  rw [trim_div H σ hf]
  have h : σ * F .a x ≤ 2 * F .t x := calc
    _ ≤ |σ * F .a x| := le_abs_self _
    _ = _ := abs_mul _ _
    _ ≤ |F .a x| := mul_le_of_le_one_left (abs_nonneg _) hs
    _ ≤ _ := hc
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (monotone_cut _) (sub_nonpos.mpr h))
    (mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg _) hd)

theorem cone_nonpos (H : ℝ) (hf : ∀ j, ContDiffAt ℝ 1 (F j) x)
    (hc : Causal F x) (hd : totalDiv F x ≤ 0) : totalDiv (cone H F) x ≤ 0 :=
  trim_nonpos H (by norm_num : |(-1:ℝ)| ≤ 1)
    (fun j => (trim_smooth H 1 hf j).differentiableAt (by decide))
    (causal_mul (smoothTransition.nonneg _) hc)
    (trim_nonpos H (by norm_num : |(1:ℝ)| ≤ 1)
      (fun j => (hf j).differentiableAt (by decide)) hc hd)

def mask (H : ℝ) (x : Point) :=
  smoothTransition (side H (-1) x) * smoothTransition (side H 1 x)

theorem mask_bounds (H : ℝ) (x : Point) : mask H x ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
      (smoothTransition.le_one _)⟩

theorem core (h : 1 + 2 * clock x + |axis x| ≤ H) : mask H x = 1 := by
  have h₁ : 1 ≤ side H (-1) x := by unfold side; linarith only [h,le_abs_self (axis x)]
  have h₂ : 1 ≤ side H 1 x := by unfold side; linarith only [h,neg_le_abs (axis x)]
  rw [mask,smoothTransition.one_of_one_le h₁,smoothTransition.one_of_one_le h₂,one_mul]

theorem outside (ht : 0 ≤ clock x) (hz : H ≤ |axis x|) : mask H x = 0 := by
  unfold mask
  rcases le_abs.mp hz with h|h
  · rw [smoothTransition.zero_of_nonpos (show side H (-1) x ≤ 0 by
      unfold side; linarith only [ht,h]),zero_mul]
  · rw [smoothTransition.zero_of_nonpos (show side H 1 x ≤ 0 by
      unfold side; linarith only [ht,h]),mul_zero]

theorem cone_eq (H : ℝ) (F : Flux) (j : Dir) (x : Point) :
    cone H F j x = mask H x * F j x := by
  rw [mask,mul_assoc]
  rfl

end MHDFourCusp.MHD.CartesianEnergy
end
