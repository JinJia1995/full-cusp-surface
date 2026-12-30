import Strip
import FaadiBruno
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Algebra.Order.ToIntervalMod

/-!
# Extending a microball trace to the fixed periodic cylinder

Fold all three coordinates into the genuine open ball of radius two.
The fold is the identity on the half-ball. Its derivatives are fixed,
and the longitudinal cutoff can now be left to the ordinary local solver.
There is no smoothness assumption whatsoever on the trace outside the ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Cusp.Chain Set Metric
open scoped ContDiff
local notation "P" => Strip.Point 2
local notation "T" => (2 * Real.pi)
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : P))

private def cutoff : ContDiffBump (0:ℝ) := ⟨1/2,3/4,by norm_num,by norm_num⟩

private def oneFold (t : ℝ) := Real.arcsin (cutoff (Real.sin t) * Real.sin t)

private theorem oneFold_smooth : ContDiff ℝ ∞ oneFold := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  have lt : |cutoff (Real.sin t) * Real.sin t| < 1 := by
    by_cases h : 3/4 ≤ |Real.sin t|
    · have eq := cutoff.zero_of_le_dist (x := Real.sin t) (by
        rwa [Real.dist_eq,sub_zero])
      rw [eq,zero_mul,abs_zero]
      exact zero_lt_one
    rw [abs_mul,abs_of_nonneg cutoff.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) cutoff.le_one).trans_lt
      ((not_le.mp h).trans (by norm_num))
  exact (Real.contDiffAt_arcsin (abs_lt.mp lt).1.ne' (abs_lt.mp lt).2.ne).comp t
    (((cutoff.contDiff.comp Real.contDiff_sin).mul Real.contDiff_sin).contDiffAt)

private theorem oneFold_period : Function.Periodic oneFold T := by
  intro t
  simp only [oneFold,Real.sin_add_two_pi]

private theorem oneFold_id {t : ℝ} (h : |t| ≤ 1/2) : oneFold t = t := by
  have eq := cutoff.one_of_mem_closedBall (x := Real.sin t) (by
    rw [mem_closedBall,Real.dist_eq,sub_zero]
    exact Real.abs_sin_le_abs.trans h)
  rw [oneFold,eq,one_mul]
  exact Real.arcsin_sin (by linarith only [(abs_le.mp h).1,Real.two_le_pi])
    (by linarith only [(abs_le.mp h).2,Real.two_le_pi])

def fold (z : P) : P := fun i => oneFold (z i)

theorem fold_smooth : ContDiff ℝ ∞ fold :=
  contDiff_pi.mpr fun i => oneFold_smooth.comp (contDiff_apply ℝ ℝ i)

theorem fold_id {z : P} (hz : ‖z‖ ≤ 1/2) : fold z = z := by
  funext i
  apply oneFold_id
  rw [← Real.norm_eq_abs]
  exact (norm_le_pi_norm z i).trans hz

theorem fold_mem (z : P) : fold z ∈ ball (0:P) 2 := by
  rw [mem_ball,dist_zero_right]
  apply lt_of_le_of_lt _ (show Real.pi/2 < 2 by linarith only [Real.pi_lt_four])
  apply (pi_norm_le_iff_of_nonneg Real.pi_div_two_pos.le).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact abs_le.mpr (Real.arcsin_mem_Icc _)

theorem fold_period (j : Fin 3) : Function.Periodic fold (T • ax j) := by
  intro z
  funext i
  by_cases h : i = j
  · subst i
    simpa [fold] using oneFold_period (z j)
  simp [fold,Pi.single_eq_of_ne h]

private theorem fold_bound_one (n : ℕ) :
    ∃ C : ℝ, ∀ z, ‖iteratedFDeriv ℝ n fold z‖ ≤ C := by
  have sm : Continuous (iteratedFDeriv ℝ n fold) :=
    fold_smooth.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:P) T).exists_bound_of_continuousOn sm.continuousOn
  refine ⟨C,fun z => ?_⟩
  let a : P := fun i => -(toIcoDiv Real.two_pi_pos 0 (z i) • T)
  have eq : (fun y => fold (y+a)) = fold := by
    funext y i
    change oneFold (y i + -(toIcoDiv Real.two_pi_pos 0 (z i) • T)) = oneFold (y i)
    rw [← sub_eq_add_neg,oneFold_period.sub_zsmul_eq]
  have hz : z + a ∈ closedBall (0:P) T := by
    rw [mem_closedBall,dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg Real.two_pi_pos.le).mpr
    intro i
    have hi := sub_toIcoDiv_zsmul_mem_Ico Real.two_pi_pos 0 (z i)
    rw [zero_add] at hi
    rw [Pi.add_apply,Real.norm_eq_abs]
    change |z i + -(toIcoDiv Real.two_pi_pos 0 (z i) • T)| ≤ T
    rw [← sub_eq_add_neg,abs_of_nonneg hi.1]
    exact hi.2.le
  have paid := hC _ hz
  rw [← iteratedFDeriv_comp_add_right,eq] at paid
  exact paid

theorem fold_bound (N : ℕ) :
    ∃ D ≥ (1:ℝ), ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ z, ‖iteratedFDeriv ℝ n fold z‖ ≤ D^n := by
  choose C hC using fold_bound_one
  let D := max 1 (Finset.univ.sup' Finset.univ_nonempty (fun j : Fin (N+1) => C j.val))
  have hd : 1 ≤ D := le_max_left _ _
  refine ⟨D,hd,?_⟩
  intro n hn hN z
  have e : C n ≤ D := (Finset.le_sup' (fun j : Fin (N+1) => C j.val)
    (Finset.mem_univ (⟨n,by omega⟩ : Fin (N+1)))).trans (le_max_right _ _)
  exact (hC n z).trans (e.trans (le_self_pow₀ hd (by omega)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The bound is chosen before the datum, its centre or its scale. -/
theorem fold_words (N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C ≥ (0:ℝ), ∀ f : P → E, (∀ z : P, ‖z‖ ≤ 2 →
      ContDiffAt ℝ ∞ f z ∧ ∀ i : ℕ, i ≤ N → ‖iteratedFDeriv ℝ i f z‖ ≤ A) →
      ContDiff ℝ ∞ (f ∘ fold) ∧
      ∀ z, ∀ α : List (Fin 3), α.length ≤ N → ‖mixed ax α (f ∘ fold) z‖ ≤ C := by
  obtain ⟨D,hD,bd⟩ := fold_bound N
  have hD₀ := zero_le_one.trans hD
  refine ⟨(N.factorial:ℝ)*A*D^N,by positivity,?_⟩
  intro f h
  have on (z : P) (hz : z ∈ ball (0:P) 2) := h z (by
    rw [mem_ball,dist_zero_right] at hz; exact hz.le)
  have smooth : ContDiff ℝ ∞ (f ∘ fold) :=
    contDiff_iff_contDiffAt.mpr fun z => (on _ (fold_mem z)).1.comp z fold_smooth.contDiffAt
  refine ⟨smooth,?_⟩
  intro z α hn
  have outer : ContDiffOn ℝ ∞ f (ball (0:P) 2) := fun y hy => (on y hy).1.contDiffWithinAt
  have est := norm_iteratedFDerivWithin_comp_le (x := z) (n := α.length) (C := A) (D := D)
    outer (fold_smooth.contDiffOn (s := univ)) (WithTop.coe_le_coe.mpr le_top)
    isOpen_ball.uniqueDiffOn uniqueDiffOn_univ (fun y _ => fold_mem y) (mem_univ z)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball (fold_mem z)]
      exact (on _ (fold_mem z)).2 i (hi.trans hn))
    (fun i hi hi' => by
      rw [iteratedFDerivWithin_univ]; exact bd i hi (hi'.trans hn) z)
  rw [iteratedFDerivWithin_univ] at est
  rw [mixed_slots ax α smooth]
  have e : ∀ j : Fin 3, ‖ax j‖ = 1 := fun j => by simp [Pi.norm_single]
  refine ((iteratedFDeriv ℝ α.length (f ∘ fold) z).le_opNorm _).trans ?_
  simp only [Function.comp_apply,e,Finset.prod_const_one,mul_one]
  exact est.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hn) hA)
    (pow_le_pow_right₀ hD hn) (by positivity) (by positivity))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.fold_words
