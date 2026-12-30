import MHDFourCusp.FirstLocal

/-!
# Uniform local restart for all late members of an approximation

Choose the new lifetime and the spatial radius from an upper bound
on twelve old derivatives on one horizontal ball. The local solver
then supplies six physical derivatives. No uniform lower bound on the
new lifetime as the ball approaches a cusp is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8900
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
open Cusp PressureEnergy Set Filter Topology Regional
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (atLabel)
open FullBoundary (Development Greatest)
open scoped ContDiff

theorem uniform_restart {B c : ℝ} (hB : 0 < B) (ball : Ball c) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ H ≥ (0:ℝ), ∀ d > (0:ℝ),
      ∃ a σ A : ℝ, 0 < a ∧ a < d ∧ 0 < σ ∧ 0 ≤ A ∧
      ∀ {ξ : Space → State} (u : Development (perturbedProblem ε ξ)), Greatest u →
        ∀ t > a, ∀ x : Space,
          (∀ y, ‖y-x‖ ≤ d → let z := atLabel (t-a) y
            z ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol z ∧ ‖u.sol z-rest‖ ≤ B*ε ∧
              ∀ α : PressureWord.Word, α.length ≤ 12 → ‖PressureWord.jet α u.sol z‖ ≤ H) →
          ∀ z : Point, t-a < clock z → clock z < t+a → ‖Cartesian.spaceProj 2 z-x‖ < σ →
            z ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol z ∧ u.sol z ∈ Metric.closedBall rest c ∧
            ∀ α : PressureWord.Word, α.length ≤ 6 → ‖PressureWord.jet α u.sol z‖ ≤ A := by
  have safe : Metric.ball rest c ⊆ Ω :=
    fun _ hv => (ball.oblique (Metric.mem_closedBall.mpr (Metric.mem_ball.mp hv).le)).1
  obtain ⟨ρ,hρ,A,hA,solve⟩ := Collar.independent_patch hB.le ball.pos safe 6
  filter_upwards [solve,self_mem_nhdsWithin] with ε patch he H hH d hd
  change 0 < ε at he
  obtain ⟨L,hL,room,fee⟩ := small_disk_order 12 hH hB he hd
  let σ := (L:ℝ)⁻¹
  have hσ : 0 < σ := inv_pos.mpr hL
  let a := min (ρ*σ/2) (σ/16)/4
  have ha : 0 < a := by unfold a; positivity
  have endTime : 2*a < min (ρ*σ/2) (σ/16) := by unfold a at *; linarith only [ha]
  have ad : a < d := by
    change 2*σ < d at room
    linarith only [room,hσ,(lt_min_iff.mp endTime).2]
  refine ⟨a,3*σ/8,(1+L:ℝ)^6*A,ha,ad,by positivity,by positivity,?_⟩
  intro ξ u hu t ht x bottom
  let s := t-a
  have hs : 0 < s := sub_pos.mpr ht
  have ready : Collar.Ready (6+6) B ε L x (Collar.slab u.sol s) := by
    apply Collar.ready_scaled he hL
    intro y hy
    obtain ⟨_,sm,state,letters⟩ := bottom y (hy.trans room.le)
    refine ⟨sm.comp y (f := atLabel s) (contDiffAt_const.add (Cartesian.spatial 2).contDiff.contDiffAt),
      state,?_⟩
    intro n hn hm
    have word : ∀ β : Word n, ‖spaceJet β u.sol (atLabel s y)‖ ≤ H :=
      fun β => letters _ (by simp only [List.length_map,List.length_ofFn]; exact hm)
    exact (mul_le_mul_of_nonneg_left (spatial_norm sm hH word) (by positivity)).trans (fee n hn hm)
  have base : Collar.Base u u.sol s σ x := by
    intro z time hx
    change Cartesian.time 2 z = t-a at time
    have e : atLabel (t-a) (Cartesian.spaceProj 2 z) = z := time ▸ Collar.reconstruct z
    change 2*σ < d at room
    obtain ⟨inside,sm,_⟩ := bottom (Cartesian.spaceProj 2 z) (by linarith only [hx,hσ,room])
    rw [e] at inside sm
    have pos : 0 < clock z := hs.trans_eq time.symm
    exact ⟨inside,sm,MaterialPath.solves_near u (Subset.refl Ω) inside pos⟩
  obtain ⟨v,q⟩ := patch L s x _ hL ready
  obtain ⟨reg,range⟩ := q.attach_with_range (ball.actual hu) hs hσ (mul_pos hρ hσ) base endTime
  intro z above below point
  have short : clock z - s ≤ 2*a := by dsimp [s]; linarith only [below]
  obtain ⟨mem,sm,_,jets⟩ := reg z above.le short point.le
  refine ⟨mem,sm,Metric.ball_subset_closedBall (range z above.le short point.le),?_⟩
  intro α hα
  simpa only [one_pow,div_one] using jets α hα

end MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.ReferenceComparison.uniform_restart
