import MHDFourCusp.FirstFarData
import MHDFourCusp.FirstScale

/-!
# Common exterior radius and physical lifespan

One integer L serves for every exterior point. The local existence
time is proportional to 1/L, uniform on the full time gap 3 ε^50.
-/
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology Regional RegularCost Family
open PressureWord.Top.Joint
open FullBoundary (Development Greatest)
open scoped ContDiff

variable {N P Q : ℕ} {ε η ρ W : ℝ} {ξ : Space → State}

theorem SmallData.weaken_power (h : SmallData N P ε ξ) (he : ε ∈ Ioc (0:ℝ) 1)
    (hle : Q ≤ P) : SmallData N Q ε ξ :=
  ⟨h.1,h.2.trans (pow_le_pow_of_le_one he.1.le he.2 (Nat.mul_le_mul_left _ hle))⟩

theorem Ball.actual (h : Ball η) {u : Development (perturbedProblem ε ξ)}
    (hu : Greatest u) : Collar.Physical u u.sol η :=
  ⟨hu,rfl,rfl,rfl,fun _ => rfl,
    fun _ hv => h.speed ε ξ _ (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hv).le),
    fun _ _ => rfl⟩

namespace ReferenceComparison

theorem exterior_radius (hρ : 0 < ρ) (hW : 0 < W) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ L : ℕ, 0 < (L:ℝ) ∧ (L:ℝ)⁻¹ ≤ ε^30 ∧
      3*ε^50 < min (ρ*(L:ℝ)⁻¹/2) ((L:ℝ)⁻¹/16) ∧
      2*(L:ℝ)⁻¹ ≤ W/2*ε^6 := by
  have tiny : ∀ᶠ e in 𝓝 (0:ℝ), 3*e^20 < min (ρ/4) (1/32) ∧ 2*e^24 < W/2 := by
    exact ((show ContinuousAt (fun e : ℝ => 3*e^20) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; positivity)).and
      ((show ContinuousAt (fun e : ℝ => 2*e^24) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using half_pos hW))
  filter_upwards [tiny.filter_mono nhdsWithin_le_nhds,Ioc_mem_nhdsGT zero_lt_one] with ε small he
  obtain ⟨L,hL,lo,hi⟩ := PressureWord.Top.Joint.Collar.inverse_radius
    (show ε^30 ∈ Ioc (0:ℝ) 1 from ⟨pow_pos he.1 _,pow_le_one₀ he.1.le he.2⟩)
  obtain ⟨p,q⟩ := lt_min_iff.mp small.1
  refine ⟨L,hL,hi,lt_min ?_ ?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right p (pow_pos he.1 30),mul_le_mul_of_nonneg_left lo hρ.le]
  · linarith only [mul_lt_mul_of_pos_right q (pow_pos he.1 30),lo]
  · linarith only [mul_lt_mul_of_pos_right small.2 (pow_pos he.1 6),hi]

theorem away_disk {x y : Space} {a σ : ℝ} (hx : W*ε^6 ≤ |x 0-a|)
    (room : 2*σ ≤ W/2*ε^6) (hy : ‖y-x‖ ≤ 2*σ) : W/2*ε^6 ≤ |y 0-a| := by
  have d : |x 0-y 0| ≤ W/2*ε^6 := by
    rw [abs_sub_comm,← Real.norm_eq_abs]
    exact (norm_le_pi_norm (y-x) 0).trans (hy.trans room)
  linarith only [d,hx,abs_sub_le (x 0) (y 0) a]

end ReferenceComparison
end MHDFourCusp.MHD.CartesianEnergy
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.exterior_radius
