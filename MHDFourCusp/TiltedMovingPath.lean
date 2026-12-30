import MHDFourCusp.TiltedMovingRoof
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Differentiation along the selected physical contact

Trace bounds use only the interior of the physical region. One last
unscaled derivative secures the existence of each trace, and is excluded
from the size of the resulting estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 6800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X)
open scoped ContDiff

def sectionAt (q : Angles → ℝ) (z : Angles) : Base := (z,q z)
def trajectory (T q : Angles → ℝ) := graph T ∘ sectionAt q
def follow {E : Type} [NormedAddCommGroup E] (T q : Angles → ℝ) (f : X → E) :=
  terminal T f ∘ sectionAt q

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b τ B C D : ℝ} {T q : Angles → ℝ} {f : X → E} {z : Angles} {n : ℕ}

theorem section_smooth {k : WithTop ℕ∞} (l : ContDiff ℝ k q) :
    ContDiff ℝ k (sectionAt q) := contDiff_id.prodMk l

theorem trajectory_smooth {k : WithTop ℕ∞} (g : ContDiff ℝ k T) (l : ContDiff ℝ k q) :
    ContDiff ℝ k (trajectory T q) := (graph_smooth g).comp (section_smooth l)

theorem follow_smooth (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (g : ContDiff ℝ n T) (l : ContDiff ℝ n q)
    (inside : ∀ y, q y ∈ Ioo a b)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+1 → ‖iteratedFDeriv ℝ j f v‖ ≤ B) :
    ContDiff ℝ n (follow T q f) := by
  have top := terminal_smooth _ hτ lo g sm pay
  rw [contDiff_iff_contDiffAt]
  intro y
  have mem : sectionAt q y ∈ slab a b := inside y
  exact ((top _ mem).contDiffAt ((open_slab a b).mem_nhds mem)).comp (f := sectionAt q)
    y (section_smooth l).contDiffAt

theorem follow_deriv (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (g : ContDiff ℝ 1 T) (l : ContDiff ℝ 1 q)
    (inside : ∀ y, q y ∈ Ioo a b)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ 2 → ‖iteratedFDeriv ℝ j f v‖ ≤ B) :
    fderiv ℝ (follow T q f) = fun y =>
      (follow T q (fderiv ℝ f) y).comp (fderiv ℝ (trajectory T q) y) := by
  have first (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
    simpa only [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] using pay v hv 1 (by decide)
  have second (v) (hv : v ∈ below T a b) : ‖fderiv ℝ (fderiv ℝ f) v‖ ≤ B := by
    have s := pay v hv (0+1+1) le_rfl
    rwa [← norm_iteratedFDeriv_fderiv,← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at s
  funext y
  have mem : sectionAt q y ∈ slab a b := inside y
  have path := ((section_smooth l).differentiable le_rfl y).hasFDerivAt
  have step := (terminal_deriv hτ lo g sm first second mem).comp y path
  have d := (((graph_smooth g).differentiable le_rfl (sectionAt q y)).hasFDerivAt.comp y path)
  rw [follow,trajectory,step.fderiv,d.fderiv]
  rfl

theorem follow_value (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (inside : ∀ y, q y ∈ Ioo a b)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (first : ∀ v ∈ below T a b, ‖fderiv ℝ f v‖ ≤ B)
    (pay : ∀ v ∈ below T a b, ‖f v‖ ≤ C) (z : Angles) : ‖follow T q f z‖ ≤ C := by
  have mem : sectionAt q z ∈ slab a b := inside z
  apply le_of_tendsto ((uniform hτ lo sm first).1.tendsto_at mem).norm
  filter_upwards [Ico_mem_nhdsLT (neg_lt_zero.mpr hτ)] with r hr
  exact pay _ (inset_mem lo hr mem)

private theorem convolution_price (n : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ((i.factorial : ℝ)*C*D^i) * D^(n-i+1)) ≤
      ((n+1).factorial : ℝ)*C*D^(n+1) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), (n.factorial : ℝ)*C*D^(n+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range_succ_iff.mp hi
      have h : n.choose i * i.factorial ≤ n.factorial := by
        exact (Nat.le_mul_of_pos_right _ (n-i).factorial_pos).trans_eq
          (Nat.choose_mul_factorial_mul_factorial hi')
      have h' : (n.choose i : ℝ)*i.factorial ≤ n.factorial := by exact_mod_cast h
      rw [← mul_assoc,← mul_assoc,mul_assoc _ (D^i),← pow_add,
        show i+(n-i+1) = n+1 by omega]
      gcongr
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,
        Nat.factorial_succ,Nat.cast_mul,mul_assoc]

/-- The physical jet of order n+1 is used for the limit only. A smaller
uniform price for the first n derivatives survives the passage to
contact and the change of label. -/
theorem follow_price (hτ : 0 < τ) (lo : ∀ y, τ < T y)
    (g : ContDiff ℝ n T) (l : ContDiff ℝ n q)
    (inside : ∀ y, q y ∈ Ioo a b)
    (sm : ∀ v ∈ below T a b, ContDiffAt ℝ ∞ f v)
    (pay : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n+1 → ‖iteratedFDeriv ℝ j f v‖ ≤ B)
    (fine : ∀ v ∈ below T a b, ∀ j : ℕ, j ≤ n → ‖iteratedFDeriv ℝ j f v‖ ≤ C)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (path : ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (trajectory T q) z‖ ≤ D^j) :
    ‖iteratedFDeriv ℝ n (follow T q f) z‖ ≤ (n.factorial : ℝ)*C*D^n := by
  induction n using Nat.case_strong_induction_on generalizing E with
  | hz =>
    have first (v) (hv : v ∈ below T a b) : ‖fderiv ℝ f v‖ ≤ B := by
      simpa only [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] using pay v hv 1 le_rfl
    have small (v) (hv : v ∈ below T a b) : ‖f v‖ ≤ C := by
      simpa only [norm_iteratedFDeriv_zero] using fine v hv 0 le_rfl
    simpa only [norm_iteratedFDeriv_zero,Nat.factorial_zero,Nat.cast_one,one_mul,pow_zero,mul_one]
      using follow_value hτ lo inside sm first small z
  | hi n ih =>
    have sm' (v) (hv : v ∈ below T a b) : ContDiffAt ℝ ∞ (fderiv ℝ f) v :=
      (sm v hv).fderiv_right (by simp)
    have high (v) (hv : v ∈ below T a b) (j : ℕ) (hj : j ≤ n+1) :
        ‖iteratedFDeriv ℝ j (fderiv ℝ f) v‖ ≤ B := by
      rw [norm_iteratedFDeriv_fderiv]
      exact pay v hv _ (Nat.succ_le_succ hj)
    have small (v) (hv : v ∈ below T a b) (j : ℕ) (hj : j ≤ n) :
        ‖iteratedFDeriv ℝ j (fderiv ℝ f) v‖ ≤ C := by
      rw [norm_iteratedFDeriv_fderiv]
      exact fine v hv _ (Nat.succ_le_succ hj)
    have add : (n : WithTop ℕ∞) + 1 ≤ (n.succ : ℕ) := by simp
    have one : (1 : WithTop ℕ∞) ≤ (n.succ : ℕ) := by simp
    have lower : (n : WithTop ℕ∞) ≤ (n.succ : ℕ) := by exact_mod_cast n.le_succ
    have F : ContDiff ℝ n (follow T q (fderiv ℝ f)) :=
      follow_smooth hτ lo (g.of_le lower) (l.of_le lower) inside sm' high
    have G : ContDiff ℝ n (fderiv ℝ (trajectory T q)) :=
      (trajectory_smooth g l).fderiv_right add
    have price (i) (hi : i ∈ Finset.range (n+1)) :
        ‖iteratedFDeriv ℝ i (follow T q (fderiv ℝ f)) z‖ ≤ (i.factorial : ℝ)*C*D^i := by
      have hi' := Finset.mem_range_succ_iff.mp hi
      have d : (i : WithTop ℕ∞) ≤ (n.succ : ℕ) := by exact_mod_cast hi'.trans n.le_succ
      exact ih i hi' (g.of_le d) (l.of_le d) sm'
        (fun v hv j hj => high v hv j (hj.trans (Nat.succ_le_succ hi')))
        (fun v hv j hj => small v hv j (hj.trans hi'))
        (fun j hj hj' => path j hj (hj'.trans (hi'.trans n.le_succ)))
    have price' (i : ℕ) : ‖iteratedFDeriv ℝ (n-i) (fderiv ℝ (trajectory T q)) z‖ ≤
        D^(n-i+1) := by
      rw [norm_iteratedFDeriv_fderiv]
      exact path _ (Nat.succ_pos _) (Nat.succ_le_succ (Nat.sub_le _ _))
    have step := follow_deriv hτ lo (g.of_le one) (l.of_le one) inside sm
      (fun v hv j hj => pay v hv j (by omega))
    rw [← norm_iteratedFDeriv_fderiv,step]
    refine ((ContinuousLinearMap.compL ℝ Angles X E).norm_iteratedFDeriv_le_of_bilinear_of_le_one
      F G z (le_refl (n : WithTop ℕ∞)) (ContinuousLinearMap.norm_compL_le ℝ Angles X E)).trans ?_
    apply le_trans _ (convolution_price n hC hD)
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul (mul_le_mul_of_nonneg_left (price i hi) (by positivity))
      (price' i) (norm_nonneg _) (by positivity)

#print axioms follow_deriv
#print axioms follow_price
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
