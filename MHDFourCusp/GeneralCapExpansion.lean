import MHDFourCusp.GeneralCapRegular

/-!
# Displacements and timing corrections of the variable plane profile
-/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullCover (Angles)
open CartesianEnergy.Sobolev (normTen)
open scoped ContDiff

def Expansion (d : Localization.Profile) (ε B : ℝ) (S P : Angles → ℝ) : Prop :=
  let eT := fun y => S y - (d.τ/ε+d.σ)
  let eX := fun y => P y - (d.c*S y+d.ξ)
  (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
    ‖iteratedFDeriv ℝ j eT z‖ ≤ (2*B+3)*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ (2*B+3)*ε) ∧
    normTen eT + normTen eX ≤ 22*(2*B+3)*ε

theorem add_error_constant {f : Angles → ℝ} {z : Angles} {n : ℕ} {C c D : ℝ}
    (sm : ContDiffAt ℝ n f z) (h : ‖iteratedFDeriv ℝ n f z‖ ≤ C) (hc : |c| ≤ D) :
    ‖iteratedFDeriv ℝ n (fun y => f y+c) z‖ ≤ C + D := by
  have fixed : ‖iteratedFDeriv ℝ n (fun _ : Angles => c) z‖ ≤ D := by
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hc
    | succ n =>
      rw [iteratedFDeriv_succ_const,Pi.zero_apply,norm_zero]
      exact (abs_nonneg c).trans hc
  rw [iteratedFDeriv_add_apply' sm (contDiffAt_const (c := c))]
  exact (norm_add_le _ _).trans (add_le_add h fixed)

theorem Located.expansion {d : Localization.Profile} {ε B τ x : ℝ} {S P : Angles → ℝ}
    (he : ε ∈ Ioc 0 1) (speed : |d.c| ≤ 2)
    (timeError : |τ-(d.τ/ε+d.σ)| ≤ B*ε)
    (placeError : |x-(d.c*τ+d.ξ)| ≤ 2*B*ε)
    (h : Located ε τ x S P) :
    Expansion d ε B S P := by
  have time := h.smooth
  have place := h.position
  have bounds := h.price
  unfold Expansion
  intro eT eX
  have small : ε^16 ≤ ε := by
    simpa using pow_le_pow_of_le_one he.1.le he.2 (show 1 ≤ 16 by decide)
  have size := speed
  have weak : |τ-(d.τ/ε+d.σ)| ≤ 2*B*ε := by linarith only [timeError,abs_nonneg (τ-(d.τ/ε+d.σ))]
  have cost : ε+2*B*ε+2*ε = (2*B+3)*ε := by ring
  have price (z : Angles) (j : ℕ) (hj : j ≤ 10) :
      ‖iteratedFDeriv ℝ j eT z‖ ≤ (2*B+3)*ε ∧
      ‖iteratedFDeriv ℝ j eX z‖ ≤ (2*B+3)*ε := by
    have degree : (j : WithTop ℕ∞) ≤ 10 := by exact_mod_cast hj
    have dt : ContDiffAt ℝ j (fun y => S y-τ) z := (time.of_le degree).contDiffAt.sub contDiffAt_const
    have dp : ContDiffAt ℝ j (fun y => P y-x) z := (place.of_le degree).contDiffAt.sub contDiffAt_const
    have p := (bounds z j hj).1.trans small
    have q := (bounds z j hj).2.trans small
    constructor
    · have eq : eT = fun y => (S y-τ) + (τ - (d.τ/ε + d.σ)) := by
        funext y
        unfold eT
        ring
      rw [eq,← cost]
      exact (add_error_constant dt p weak).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) he.1.le))
    · let δ := x-(d.c*τ+d.ξ)
      have eq : eX = fun y => (P y-x+δ) + (-d.c) • (S y-τ) := by
        funext y
        unfold eX δ
        simp only [smul_eq_mul]
        ring
      have shifted : ContDiffAt ℝ j (fun y => P y-x+δ) z := dp.add contDiffAt_const
      have drift : ‖iteratedFDeriv ℝ j (fun y => (-d.c) • (S y-τ)) z‖ ≤ 2*ε := by
        rw [iteratedFDeriv_const_smul_apply' dt]
        refine (norm_smul_le (-d.c) (iteratedFDeriv ℝ j (fun y => S y-τ) z)).trans ?_
        rw [norm_neg,Real.norm_eq_abs]
        exact mul_le_mul size p (norm_nonneg _) (by norm_num)
      rw [eq,← cost,iteratedFDeriv_add_apply' shifted (dt.const_smul (-d.c))]
      exact (norm_add_le _ _).trans (add_le_add (add_error_constant dp q placeError) drift)
  refine ⟨price,?_⟩
  unfold normTen
  have sum (f : Angles → ℝ) (h : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
      ‖iteratedFDeriv ℝ j f z‖ ≤ (2*B+3)*ε) :
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j f z‖) ≤ 11*((2*B+3)*ε) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range 11, (2*B+3)*ε := by
        apply Finset.sum_le_sum
        intro j hj
        exact ciSup_le fun z => h z j (Finset.mem_range_succ_iff.mp hj)
      _ = 11*((2*B+3)*ε) := by simp
  exact (add_le_add (sum eT (fun z j hj => (price z j hj).1))
    (sum eX (fun z j hj => (price z j hj).2))).trans_eq (by ring)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.add_error_constant
#print axioms MHDFourCusp.MHD.General.Comparison.Located.expansion
