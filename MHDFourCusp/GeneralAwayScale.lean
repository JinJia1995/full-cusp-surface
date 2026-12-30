import MHDFourCusp.FirstScale
import MHDFourCusp.GeneralAwayData

/-!
# Integer scales for a time window of three times ε⁵⁰
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullBoundary (Development Greatest)
open PressureWord.Top.Joint.Fiber (atLabel)
open PressureWord.Top.Joint.Collar (instant space_axis)
open PressureWord.Top.Joint
open CartesianEnergy.FiniteLimit (lowerDomain along)
open scoped ContDiff
variable {R G T : ℝ → ℝ} {β ε ρ r H B L s F c l : ℝ} {n N p P q k : ℕ}
  {τ x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State} {S : Set State}
  {u : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}
variable {σ : ℝ}

theorem disk_cost (he : ε ∈ Ioc (0:ℝ) 1) (hs : 0 < σ) (hσ : σ ≤ ε^40)
    (hB : 0 ≤ B) {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ≤ B*(ε^(36*n))⁻¹) :
    σ^n*v ≤ B*ε := by
  have hε := he.1
  refine (mul_le_mul_of_nonneg_left hv (pow_pos hs n).le).trans ?_
  rw [← mul_assoc,mul_comm _ B,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),← pow_succ']
  refine (pow_le_pow_left₀ hs.le hσ n).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one hε.le he.2 (by omega)

theorem exterior_scale (hρ : 0 < ρ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ L : ℕ, 0 < (L:ℝ) ∧ ε^40/2 ≤ (L:ℝ)⁻¹ ∧ (L:ℝ)⁻¹ ≤ ε^40 ∧
      3*ε^50 < min (ρ*(L:ℝ)⁻¹/2) ((L:ℝ)⁻¹/16) ∧
      2*(L:ℝ)⁻¹ ≤ ε^7 := by
  have tiny : ∀ᶠ e in 𝓝 (0:ℝ), 3*e^10 < min (ρ/4) (1/32) ∧ 2*e^33 < 1 := by
    exact ((show ContinuousAt (fun e : ℝ => 3*e^10) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; positivity)).and
      ((show ContinuousAt (fun e : ℝ => 2*e^33) 0 by fun_prop).eventually_lt
        continuousAt_const (by simp))
  filter_upwards [tiny.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one] with ε small he
  obtain ⟨L,hL,lo,hi⟩ := PressureWord.Top.Joint.Collar.inverse_radius
    (show ε^40 ∈ Ioc (0:ℝ) 1 from ⟨pow_pos he.1 _,pow_le_one₀ he.1.le he.2⟩)
  obtain ⟨p,q⟩ := lt_min_iff.mp small.1
  refine ⟨L,hL,lo,hi,lt_min ?_ ?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right p (pow_pos he.1 40),mul_le_mul_of_nonneg_left lo hρ.le]
  · linarith only [mul_lt_mul_of_pos_right q (pow_pos he.1 40),lo]
  · linarith only [mul_lt_mul_of_pos_right small.2 (pow_pos he.1 7),hi]

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.disk_cost
#print axioms MHDFourCusp.MHD.General.Comparison.exterior_scale
