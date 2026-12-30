import MHDFourCusp.GeneralCompareLift
import MHDFourCusp.OrderControl

/-!
# Two actual solutions in the same uniform coefficient neighborhood
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {N P k j n : ℕ} {β ε θ r B L c A C : ℝ} {K : Set State}
  {φ : ℝ → State} {d : PlaneBounds} {R G T : ℝ → ℝ} {τ : Family → ℝ}
  {U V W : Field} {z : Point} {w : PlaneRays.Profile}

theorem solution (g : General.Reference N n β φ ε B L d τ G T w)
    (hr : Interior ε G R) (ht : θ ∈ Icc (0:ℝ) 1)
    (hl : L*ε ≤ r) (hk : Metric.closedBall (background β) r ⊆ K) :
    Solution K R θ (planeLift w) := by
  refine ⟨?_,?_,?_,plane_periodic w⟩
  · intro s hs y hy
    apply hk
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (g.state _ (buffered hr ht s hs y hy)).small.trans hl
  · exact fun s hs y hy => (lift_smooth g hr ht s hs y hy).of_le (by simp)
  · exact fun s hs y hy =>
      (physical g.regular (g.present _ (buffered hr ht s hs y hy))).2.1

theorem neighbors (g : General.Reference N n β φ ε B L d τ G T w)
    (hr : Interior ε G R) (hl : ε^2+L*ε ≤ r) (hk : Metric.closedBall (background β) r ⊆ K)
    (b : CartesianEnergy.Bootstrap ε R θ V (planeLift w)) :
    Nearby K R (majorant ε (B+1) τ) θ V (planeLift w) := by
  have he := g.amplitude.1
  have he' := g.amplitude.2.le
  have v := solution g hr b.time (by linarith only [hl,sq_nonneg ε] : L*ε ≤ r) hk
  have grad := lift_spatial g hr b.time
  refine ⟨b.time,⟨?_,b.smooth,b.equation,b.periods⟩,v,?_,?_⟩
  · intro s hs y hy
    let z := push R (event s y)
    have hv : ‖V z - planeLift w z‖ ≤ ε^2 := b.small s hs y hy
    have hw : ‖planeLift w z - (background β)‖ ≤ L*ε :=
      (g.state _ (buffered hr b.time s hs y hy)).small
    apply hk
    rw [Metric.mem_closedBall,dist_eq_norm]
    have tri := dist_triangle (V z) (planeLift w z) (background β)
    simp only [dist_eq_norm] at tri
    exact tri.trans ((add_le_add hv hw).trans hl)
  · intro s hs y hy j
    let z := push R (event s y)
    have hd := b.first s hs y hy j
    erw [Divergence.spatial,fderiv_sub ((b.smooth s hs y hy).differentiableAt (by decide))
      ((v.smooth s hs y hy).differentiableAt (by decide)),ContinuousLinearMap.sub_apply] at hd
    change ‖Divergence.spatial V z j - Divergence.spatial (planeLift w) z j‖ ≤ ε^2 at hd
    refine le_trans ?_ (enlarge he he' B τ (clock z))
    have hh := (norm_add_le (Divergence.spatial V z j - Divergence.spatial (planeLift w) z j)
      (Divergence.spatial (planeLift w) z j)).trans (add_le_add hd (grad s hs y hy j))
    rwa [sub_add_cancel] at hh
  · intro s hs y hy j
    exact (grad s hs y hy j).trans ((le_add_of_nonneg_left (sq_nonneg _)).trans
      (enlarge he he' B τ _))


theorem jet_input (g : General.Reference N n β φ ε B L d τ G T w)
    (hr : Interior ε G R) (hl : ε^2+L*ε ≤ r) (hk : Metric.closedBall (background β) r ⊆ K)
    (b : Higher N ε R θ V (planeLift w)) (hj : j ≤ N) :
    under R θ (fun z => JetInput K j (planePower N) L V
      (planeLift w) z ε (majorant ε (B+1) τ (clock z))) := by
  have nb := neighbors g hr hl hk b.toBootstrap
  intro s hs y hy
  exact ⟨g.amplitude.1,g.amplitude.2.le,(norm_nonneg _).trans (nb.left s hs y hy 0),
    nb.perturbed.values s hs y hy,nb.background.values s hs y hy,
    b.regular s hs y hy,lift_smooth g hr b.time s hs y hy,
    b.localEq s hs y hy,ambient g.regular (g.present _ (buffered hr b.time s hs y hy)),
    nb.left s hs y hy,nb.right s hs y hy,
    fun i _ hi => lift_jets g hr b.time s hs y hy i (by omega),
    fun i hi => b.jets s hs y hy i (by omega)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.solution
#print axioms MHDFourCusp.MHD.General.Comparison.neighbors
#print axioms MHDFourCusp.MHD.General.Comparison.jet_input
