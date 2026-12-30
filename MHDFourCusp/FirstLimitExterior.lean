import MHDFourCusp.FirstLimitBase
import MHDFourCusp.FirstExterior

/-!
# Common smooth approximation bounds in the exterior

Before the last regular horizontal time the bound holds at every
longitude. Upstairs the exterior disks take over, with overlap. Retain
the same physical state ball needed for the limiting development.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 8800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp PressureEnergy Set Filter Topology Regional FullBoundary Family
open PressureWord (jet)
open ReferenceComparison (horizontal_exterior_ball)
open scoped ContDiff

theorem flat_and_exterior {N : ℕ} (hN : 21 ≤ N) {r c W : ℝ}
    (hr : 0 < r) (ball : Ball c) (hW : 0 < W) :
    ∃ P : ℕ, 0 < P ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ {D C T U τ a x}, Ready ε 1 D r C T U τ a x →
      ∀ (ξ : ℕ → Space → State) (d : ∀ j, Development (perturbedProblem ε (ξ j))),
        (∀ j, (ContDiff ℝ ∞ (ξ j) ∧ GraphStep.Periods (ξ j)) ∧ SmallData N P ε (ξ j) ∧
          (∀ z, Divergence.datumDiv (ξ j) z = 0) ∧ Greatest (d j)) →
        let s := τ rightFast-ε^50
        ∀ z : Point, 0 < clock z → clock z < s+3*ε^50 →
        (clock z < s+ε^50/2 ∨ W*ε^6 ≤ |axis z-x rightFast|) →
        ∃ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ i, ∀ p ∈ Metric.ball z δ,
          p ∈ (d i).dom ∧ ContDiffAt ℝ ∞ (d i).sol p ∧
          (d i).sol p ∈ Metric.closedBall rest c ∧
          ∀ α : PressureWord.Word, α.length ≤ 12 → ‖jet α (d i).sol p‖ ≤ H := by
  obtain ⟨P,hP,cmp⟩ := flat_words (by omega : 15 ≤ N) hr ball
  obtain ⟨Q,_,ext⟩ := horizontal_exterior_ball (m := 12) ball hN hr hW
  refine ⟨max P Q,hP.trans_le (le_max_left _ _),?_⟩
  filter_upwards [cmp,ext,Ioc_mem_nhdsGT zero_lt_one] with ε base outer he D C T U τ a x g ξ d input
    s z ht up loc
  by_cases early : clock z < s+ε^50/2
  · obtain ⟨H,hH,words⟩ := base g ξ d fun j =>
      ⟨(input j).1,(input j).2.1.weaken_power he (le_max_left _ _),(input j).2.2⟩
    have before : clock z < τ rightFast-ε^50/2 := by
      rw [show τ rightFast-ε^50/2 = s+ε^50/2 by dsimp [s]; ring]
      exact early
    have room := clock.continuous.continuousAt.eventually (Ioo_mem_nhds ht before)
    obtain ⟨δ,hδ,near⟩ := Metric.mem_nhds_iff.mp room
    exact ⟨δ,hδ,H,hH,fun i p hp => words i p (near hp).1 (near hp).2⟩
  have away := loc.resolve_left early
  obtain ⟨σ,A,hσ,hA,disks⟩ := outer
  let y := Cartesian.spaceProj 2 z
  have lt : s < clock z := (lt_add_of_pos_right _ (half_pos (pow_pos he.1 50))).trans_le
    (le_of_not_gt early)
  have near : ∀ᶠ p in 𝓝 z, clock p ∈ Ioo s (s+3*ε^50) ∧ ‖Cartesian.spaceProj 2 p-y‖ < σ :=
    (clock.continuous.continuousAt.eventually (Ioo_mem_nhds lt up)).and
      (((Cartesian.spaceProj 2).continuous.continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds (show ‖Cartesian.spaceProj 2 z-y‖ < σ by simpa only [y,sub_self,norm_zero] using hσ)))
  obtain ⟨δ,hδ,room⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ,hδ,A,hA,?_⟩
  intro i p hp
  obtain ⟨⟨lo,high⟩,width⟩ := room hp
  obtain ⟨sm,size,div,great⟩ := input i
  obtain ⟨reg,values⟩ := (disks g (ξ i) sm (size.weaken_power he (le_max_right _ _))
    div (d i) great).2.2 y away
  have delta : clock p-s ≤ 3*ε^50 := by linarith only [high]
  obtain ⟨mem,smooth,_,jets⟩ := reg p lo.le delta width.le
  exact ⟨mem,smooth,Metric.ball_subset_closedBall (values p lo.le delta width.le),
    fun α hα => by simpa only [one_pow,div_one] using jets α hα⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.flat_and_exterior
