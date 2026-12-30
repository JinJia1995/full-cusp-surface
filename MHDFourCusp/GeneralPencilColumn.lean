import MHDFourCusp.TiltedMovingTube
import MHDFourCusp.GeneralStripContinuity

/-!
# Initial derivative bound from a uniformly bounded variable branch
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart db D)
open MaterialShrink (normalUnits)
open CartesianEnergy (perturbedProblem)
open scoped ContDiff

theorem Budget.entry_column_at (w : Budget) (i : Family) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ →
      ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart} {t₀ c k K : ℝ}
        {a b : Strip.Point 2} {g : Icc a b → ℝ} (_d : Trial u q₀ t₀ i ε g w),
        Source u q₀ t₀ ε c k K a b → q₀.e = e₀.scaled ε →
        (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ M*ε) →
        ∀ y : Icc a b, ‖D db q₀.U (atLabel t₀ y)‖ ≤ C*ε := by
  refine ⟨max 0 H₀ + w.B₀,add_nonneg (le_max_left _ _) w.hB,?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,CartesianEnergy.FiniteLimit.small_entry M hR₀] with ε he fee e₀ U₀ branch
  intro P u q₀ t₀ c k K a b g d src row initial y
  let z := d.F (atLabel 0 y)
  let f := state d.q z
  have sm : Smooth d.q z := (d.data 0 ⟨le_rfl,d.pos⟩ y).1
  have meet : d.q.graph z = q₀.graph (atLabel t₀ y) := by
    simp only [z,d.clock,zero_mul,add_zero,Chart.graph,d.initial y]
  have agree : d.q.u =ᶠ[𝓝 (d.q.graph z)] q₀.u :=
    (d.data 0 ⟨le_rfl,d.pos⟩ y).2.2.2.2.2.trans (by rw [meet]; exact (src.field y).symm)
  have same : D db d.q.U z = D db q₀.U (atLabel t₀ y) := by
    rw [← (cartesian_gradient sm).1,← (cartesian_gradient (src.smooth y)).1]
    unfold D
    rw [agree.fderiv_eq (𝕜 := ℝ),meet]
    have j : d.q.J z = q₀.J (atLabel t₀ y) := by
      simp only [z,d.clock,zero_mul,add_zero]
      exact (d.source_germ y (src.smooth y) (src.field y)).self_of_nhds
    rw [j]
  have mem : d.q.args z ∈ Metric.closedBall (U₀,0) R₀ := by
    rw [show d.q.args z = _ from d.source_args y (src.smooth y) (src.field y)]
    exact Metric.mem_closedBall.mpr ((initial y).trans (fee.le.trans (half_le_self hR₀.le)))
  have normal : ‖d.q.e.vector (d.q.args z)‖ ≤ max 0 H₀ * ε := by
    rw [d.row,row]
    change ‖ε • e₀.vector (d.q.args z)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he.1,mul_comm]
    exact mul_le_mul_of_nonneg_right ((branch.vector _ mem).trans (le_max_right _ _)) he.1.le
  have hv : ‖d.q.V z‖ ≤ w.B₀*ε := by
    let v := normalUnits ε f
    have init : ‖v‖ ≤ w.B₀ := d.jets y [] (by simp)
    have cost : ‖ε⁻¹ • d.q.V z‖ ≤ w.B₀ :=
      (norm_fst_le v.2.2).trans ((norm_snd_le v.2).trans ((norm_snd_le v).trans init))
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he.1),inv_mul_eq_div] at cost
    exact (div_le_iff₀ he.1).mp cost
  have pos := sm.valid.positive
  have eq : D db d.q.U z = d.q.e.vector (d.q.args z) + d.q.J z • d.q.V z :=
    (Chart.F_eq pos.ne').symm
  rw [← same,eq,add_mul]
  refine (norm_add_le _ _).trans (add_le_add normal ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
  exact (mul_le_of_le_one_left (norm_nonneg _) (d.cap y)).trans hv

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.entry_column_at
