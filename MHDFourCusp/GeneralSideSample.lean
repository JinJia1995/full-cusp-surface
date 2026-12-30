import MHDFourCusp.TiltedCollarSample
import MHDFourCusp.TiltedCollarProjection

/-!
# Pressure collar samples centered on arbitrary background states
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel entranceClock torusProfile torusProfile_smooth entranceClock_smooth
  entranceClock_zero torusProfile_bound uniformClockCost)
open PressureRows (Chart Eigen Args Axis D db dy)
open PressureEnergy (Space Box event)
open FullBoundary (Problem Development Greatest)
open FullCover (Angles Slope)
open Cartesian (time spaceProj)
open scoped ContDiff
variable {q f : Chart} {e : Eigen} {U : State} {x : Point} {y : Space} {N m : ℕ}
    {K : Set Args} {A B C Y R s t₀ κ ε : ℝ}

theorem sample_in_ball (U : State) (e : Eigen) (hK : Metric.closedBall (U,0) κ ⊆ K)
    (spec : ∀ v ∈ K, e.Regular v ∧ ContDiffAt ℝ ∞ e.speed v ∧ ContDiffAt ℝ ∞ e.vector v)
    (hκ : 0 < κ) (hA : 0 ≤ A) :
    ∃ B ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (N : ℕ), 1 ≤ N →
      ∀ (q : Chart) (y : Strip.Point 2) (t₀ : ℝ),
        q.e = e.scaled ε → Smooth q (atLabel t₀ y) → q.J (atLabel t₀ y) ≤ 1 →
        (∀ i : Index, |D (Cartesian.e i) q.Φ (atLabel t₀ y)| ≤ A) →
        dist (q.args (atLabel t₀ y)) (U,0) ≤ κ/2 → Cylinder q y N A ε t₀ →
        ∃ c : Chart, c.e = q.e ∧ c.u = q.u ∧ c.Φ (atLabel t₀ y) = q.Φ (atLabel t₀ y) ∧
          ∀ t ∈ spanTime t₀ ε, Sample e K N B ε c (atLabel t y) ∧
            |c.Φ (atLabel t y)-q.Φ (atLabel t₀ y)| ≤ B*ε^41 ∧
            (∀ i : Index, |D (Cartesian.e i) c.Φ (atLabel t y)-
              D (Cartesian.e i) q.Φ (atLabel t₀ y)| ≤ B*ε^24) ∧
            dist (c.args (atLabel t y)) (q.args (atLabel t₀ y)) ≤ B*ε^24 := by
  let C := rowCost e A
  let B := max (A+1) (max (12*C) (driftCost A C))
  have hA₁ : A+1 ≤ B := le_max_left _ _
  have hpos : 12*C ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hcost : driftCost A C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have small : ∀ᶠ ε : ℝ in 𝓝 0, 7*C*ε < 1/2 :=
    (show ContinuousAt (fun s : ℝ => 7*C*s) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have budget : ∀ᶠ ε : ℝ in 𝓝 0, driftCost A C*ε^24 < min (κ/2) 1 :=
    (show ContinuousAt (fun s : ℝ => driftCost A C*s^24) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using lt_min (half_pos hκ) zero_lt_one)
  refine ⟨B,by linarith only [hA,hA₁],?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds small,
    eventually_nhdsWithin_of_eventually_nhds budget,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with ε he hs hb he₁
  change 0 < ε at he
  change ε < 1 at he₁
  intro N hN q y t₀ row entry cap first args cyl
  let c := collarChart q y t₀ ε
  have windows := fun t ht => cyl.window hN he he₁.le hA row entry cap hs (t := t) ht
  refine ⟨c,rfl,rfl,(windows t₀ (start_mem _ _)).start cyl,?_⟩
  intro t ht
  have w := windows t ht
  obtain ⟨move,_,deriv,dist'⟩ := w.improved cyl hN he he₁.le hA row entry first ht
  have room : c.args (atLabel t y) ∈ K := by
    apply hK
    rw [Metric.mem_closedBall]
    refine (dist_triangle _ (q.args (atLabel t₀ y)) _).trans ?_
    exact (add_le_add (dist'.trans (lt_min_iff.mp hb).1.le) args).trans_eq (add_halves κ)
  have bound := mul_le_mul_of_nonneg_right hcost (pow_nonneg he.le 24)
  refine ⟨⟨⟨he,he₁.le⟩,row,w.regular cyl he row ht spec room,room,?_,?_⟩,
    move.trans (mul_le_mul_of_nonneg_right hpos (pow_nonneg he.le 41)),
    fun i => (deriv i).trans bound,dist'.trans bound⟩
  · intro i
    have tr := abs_sub_le (D (Cartesian.e i) c.Φ (atLabel t y))
      (D (Cartesian.e i) q.Φ (atLabel t₀ y)) 0
    rw [sub_zero,sub_zero] at tr
    exact tr.trans ((add_le_add ((deriv i).trans (lt_min_iff.mp hb).2.le)
      (first i)).trans (by rw [add_comm]; exact hA₁))
  · intro α ha
    have hx := Ioo_subset_Icc_self (w.inverse cyl ht).inside
    exact ((cyl t ht _ hx).2.2 α ha).trans (div_le_div_of_nonneg_right
      ((le_add_of_nonneg_right zero_le_one).trans hA₁) (by positivity))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.sample_in_ball
