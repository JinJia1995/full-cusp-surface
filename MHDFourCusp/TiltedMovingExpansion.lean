import MHDFourCusp.TiltedMovingPlane

/-!
# From the actual plane locus to the two corrected leading profiles

The second expression subtracts cᵢ times the perturbed time graph.
The time discrepancy therefore contributes at every angular order,
including order zero.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8900
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (CenteredPencil Budget)
open scoped ContDiff

private theorem add_error_constant {f : Angles → ℝ} {z : Angles} {n : ℕ} {C c D : ℝ}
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

theorem plane_expansion {i : Family} {ε B τ a x : ℝ} {S P : Angles → ℝ}
    (he : ε ∈ Ioc 0 1) (plane : PlaneEndpoint.Close i ε B τ a x)
    (time : ContDiff ℝ 10 S) (place : ContDiff ℝ 10 P)
    (bounds : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
      ‖iteratedFDeriv ℝ j (fun y => S y-τ) z‖ ≤ ε^16 ∧
      ‖iteratedFDeriv ℝ j (fun y => P y-x) z‖ ≤ ε^16) :
    let eT := fun y => S y - (i.τ/ε + (timingData i).σ)
    let eX := fun y => P y - (i.c*S y + (timingData i).ξ)
    (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
      ‖iteratedFDeriv ℝ j eT z‖ ≤ (B+3)*ε ∧
      ‖iteratedFDeriv ℝ j eX z‖ ≤ (B+3)*ε) ∧
    (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eT z‖) +
    (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eX z‖)
      ≤ 22*(B+3)*ε := by
  intro eT eX
  have small : ε^16 ≤ ε := by
    simpa using pow_le_pow_of_le_one he.1.le he.2 (show 1 ≤ 16 by decide)
  have size : |i.c| ≤ 2 := by linarith only [Wall.rest_bound i]
  have cost : ε+B*ε+2*ε = (B+3)*ε := by ring
  have price (z : Angles) (j : ℕ) (hj : j ≤ 10) :
      ‖iteratedFDeriv ℝ j eT z‖ ≤ (B+3)*ε ∧
      ‖iteratedFDeriv ℝ j eX z‖ ≤ (B+3)*ε := by
    have degree : (j : WithTop ℕ∞) ≤ 10 := by exact_mod_cast hj
    have dt : ContDiffAt ℝ j (fun y => S y-τ) z := (time.of_le degree).contDiffAt.sub contDiffAt_const
    have dp : ContDiffAt ℝ j (fun y => P y-x) z := (place.of_le degree).contDiffAt.sub contDiffAt_const
    have p := (bounds z j hj).1.trans small
    have q := (bounds z j hj).2.trans small
    constructor
    · have eq : eT = fun y => (S y-τ) + (τ - (i.τ/ε + (timingData i).σ)) := by
        funext y
        unfold eT
        ring
      rw [eq,← cost]
      exact (add_error_constant dt p plane.time).trans (le_add_of_nonneg_right
        (mul_nonneg (by norm_num) he.1.le))
    · let δ := x-(i.c*τ+(timingData i).ξ)
      have eq : eX = fun y => (P y-x+δ) + (-i.c) • (S y-τ) := by
        funext y
        unfold eX δ
        simp only [smul_eq_mul]
        ring
      have shifted : ContDiffAt ℝ j (fun y => P y-x+δ) z := dp.add contDiffAt_const
      have drift : ‖iteratedFDeriv ℝ j (fun y => (-i.c) • (S y-τ)) z‖ ≤ 2*ε := by
        rw [iteratedFDeriv_const_smul_apply' dt]
        refine (norm_smul_le (-i.c) (iteratedFDeriv ℝ j (fun y => S y-τ) z)).trans ?_
        rw [norm_neg,Real.norm_eq_abs]
        exact mul_le_mul size p (norm_nonneg _) (by norm_num)
      rw [eq,← cost,iteratedFDeriv_add_apply' shifted (dt.const_smul (-i.c))]
      exact (norm_add_le _ _).trans (add_le_add (add_error_constant dp q plane.moving) drift)
  refine ⟨price,?_⟩
  have sum (f : Angles → ℝ) (h : ∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
      ‖iteratedFDeriv ℝ j f z‖ ≤ (B+3)*ε) :
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j f z‖) ≤ 11*((B+3)*ε) := by
    calc
      _ ≤ ∑ _ ∈ Finset.range 11, (B+3)*ε := by
        apply Finset.sum_le_sum
        intro j hj
        exact ciSup_le fun z => h z j (Finset.mem_range_succ_iff.mp hj)
      _ = 11*((B+3)*ε) := by simp
  exact (add_le_add (sum eT (fun z j hj => (price z j hj).1))
    (sum eX (fun z j hj => (price z j hj).2))).trans_eq (by ring)

#print axioms plane_expansion
end MHDFourCusp.Terminal.EntranceCell
end
