import MHDFourCusp.TiltedRestart27Development
import MHDFourCusp.TiltedContactBump
import MHDFourCusp.TiltedContactSpacelike

/-!
# Finite-order regularity throughout the actual spacelike region

The contact columns and the older subgraph cover the open subgraph
pointwise. Recover the equation and the magnetic constraint at the
same physical solution. The longitudinal derivative alone would not
suffice for the spacelike lower bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8900
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology Regional FullBoundary
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (Admissible Height SurfaceData)
open MHDFourCusp.Cauchy.CuspRoof (roof away peak_bounds)
open scoped ContDiff

theorem common_ball :
    ∃ c, Ball c ∧ ∀ R : Height, Admissible R → ∀ z (u : State), u ∈ Metric.closedBall rest c →
      ∀ v : State, 1/128*‖v‖^2 ≤ metric u v v -
        ∑ j : Fin 3, fderiv ℝ (MHDFourCusp.Cauchy.top R) z (Divergence.dx j) *
          metric u (symbol j u v) v := by
  obtain ⟨c,ball⟩ := exists_ball
  obtain ⟨r,hr,_,space⟩ := MHDFourCusp.Cauchy.spacelike_ball
  have sub := Metric.closedBall_subset_closedBall (x := rest) (min_le_left c r)
  refine ⟨min c r,⟨lt_min ball.pos hr,fun u hu => ball.safe u (sub hu),sub.trans ball.oblique,
    fun ε ξ u hu => ball.speed ε ξ u (sub hu)⟩,?_⟩
  exact fun R adm z u hu => space R adm z u
    (Metric.closedBall_subset_closedBall (min_le_right _ _) hu)

theorem columns_cover {ε : ℝ} (he : 0 < ε) {T : ℝ → ℝ} {τ w : Family → ℝ}
    {A X : SurfaceData} (pos : ∀ i y, τ i-ε^50 < A i y) (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → T x = τ i) (inj : Function.Injective τ) :
    let S := fun i z => A i z-(τ i-ε^50)
    ∀ z ∈ MHDFourCusp.Cauchy.under (roof T (ε^50) w S X),
      z ∈ lowerDomain T ε ∨ ∃ i x y t, z = event t x y ∧ |x-X i y| ≤ w i ∧ t ∈ Ico 0 (A i y) := by
  intro S z hz
  let y := FullAtlas.transverse z
  let x := Cartesian.longitudinal 2 z
  have hh := pow_pos he 50
  have ht : clock z < roof T (ε^50) w S X x y := hz.2
  rcases lt_or_ge (clock z) (T x-ε^50/2) with before|after
  · exact Or.inl ⟨hz.1,before⟩
  have near : ∃ i, |x-X i y| < w i := by
    by_contra! far
    rw [away wide far] at ht
    linarith only [hh,ht,after]
  obtain ⟨i,hi⟩ := near
  have ps : 0 < S i y := sub_pos.mpr (pos i y)
  have bound := mul_le_mul_of_nonneg_left (peak_bounds ((x-X i y)/w i)).2 (add_pos hh ps).le
  rw [MHDFourCusp.Cauchy.CuspRoof.inside wide hi (fun j => flat j x y) inj] at ht
  refine Or.inr ⟨i,x,y,clock z,(FullAtlas.event_coordinates z).symm,hi.le,hz.1,?_⟩
  dsimp only [S] at bound ht
  linarith only [bound,ht]

theorem weak_region {ε c : ℝ} {T : ℝ → ℝ} {τ w : Family → ℝ}
    {A X : SurfaceData} {η : PressureEnergy.Space → State}
    (v : Development (perturbedProblem ε η)) (he : 0 < ε) (ball : Ball c)
    (pos : ∀ i y, τ i-ε^50 < A i y) (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → T x = τ i) (inj : Function.Injective τ)
    (old : ∀ z ∈ lowerDomain T ε, MaterialPath.physicalDiv v z = 0 ∧
      v.sol z ∈ Metric.closedBall rest c ∧ (0 < clock z → ContDiffAt ℝ 11 v.sol z))
    (cols : ∀ i x y, |x-X i y| ≤ w i → ∀ t ∈ Ico 0 (A i y), let z := event t x y
      MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c ∧
      (0 < t → ContDiffAt ℝ 11 v.sol z)) :
    let span := fun i z => A i z-(τ i-ε^50)
    let R := roof T (ε^50) w span X
    MHDFourCusp.Cauchy.under R ⊆ v.dom →
    ∀ z ∈ MHDFourCusp.Cauchy.under R,
      v.sol z ∈ Metric.closedBall rest c ∧ v.sol z ∈ oblique ∧ MaterialPath.physicalDiv v z = 0 ∧
      (0 < clock z → ContDiffAt ℝ 11 v.sol z ∧ Divergence.SolvesAt v.sol z ∧
        Divergence.divB v.sol z = 0) := by
  intro span R inside z hz
  have data : MaterialPath.physicalDiv v z = 0 ∧ v.sol z ∈ Metric.closedBall rest c ∧
      (0 < clock z → ContDiffAt ℝ 11 v.sol z) := by
    rcases columns_cover he pos wide flat inj z hz with below|⟨i,x,y,t,rfl,near,ht⟩
    · exact old _ below
    rw [show clock (event t x y) = t from FullAtlas.time_event _ _ _]
    exact cols i x y near t ht
  refine ⟨data.2.1,ball.oblique data.2.1,data.1,?_⟩
  intro ht
  exact ⟨data.2.2 ht,
    (MaterialPath.solves_near v (Subset.refl Ω) (inside hz) ht).self_of_nhds,
    (MaterialPath.physicalDiv_eq v (inside hz) ht).symm.trans data.1⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.common_ball
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.weak_region
