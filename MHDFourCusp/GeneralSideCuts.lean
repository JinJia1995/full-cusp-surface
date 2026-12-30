import MHDFourCusp.GeneralSideSample
import MHDFourCusp.TiltedCollarTransfer

/-!
# All tilted collar jets from a short physical disk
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

theorem Interior.full_cylinder {P : Problem 2 State} {u : Development P}
    (disk : Interior u q.u s (ε^8/4) (6*ε^50) ε A (N+1) (foot q s y))
    (he : ε ∈ Ioc (0:ℝ) (1/4)) (hAB : A ≤ B) :
    Cylinder q y N B ε s := by
  intro t ht x hx
  have eq : time 2 (phys y t x) = t := by rw [phys_as_label,instant]
  have inDisk := disk (phys y t x) (by rw [eq]; exact ht.1)
    (by rw [eq]; linarith only [ht.2])
    (by rw [phys_distance]; exact (cross_iff.mp hx).trans (small_cross he))
  have h := he.1
  exact ⟨inDisk.2.1,inDisk.2.2.1,fun β hb =>
    (inDisk.2.2.2 β hb).trans (div_le_div_of_nonneg_right hAB (by positivity))⟩

theorem cuts_in_ball (U : State) (e : Eigen) (hK : Metric.closedBall (U,0) κ ⊆ K)
    (compact : IsCompact K)
    (spec : ∀ v ∈ K, e.Regular v ∧ ContDiffAt ℝ ∞ e.speed v ∧ ContDiffAt ℝ ∞ e.vector v)
    (hκ : 0 < κ) (hA : 0 ≤ A) (B : ℝ) (hN : 4 ≤ N) :
    ∃ C ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {P : Problem 2 State} {u : Development P} {q : Chart} {y : Space} {s : ℝ},
        q.e = e.scaled ε → Smooth q (atLabel s y) → q.J (atLabel s y) ≤ 1 →
        (∀ β : Word, 0 < β.length → β.length ≤ 2*N →
          ‖jet β (state q) (atLabel s y)‖ ≤ A ∧ ‖jet β q.Φ (atLabel s y)‖ ≤ A) →
        dist (q.args (atLabel s y)) (U,0) ≤ κ/2 →
        Interior u q.u s (ε^8/4) (6*ε^50) ε B (2*N+1) (foot q s y) →
        OnCuts q y N s ε C (uniformClockCost N (wordPrice N A C)) := by
  obtain ⟨L,hL,samples⟩ := sample_in_ball U e hK spec hκ (hA.trans (le_max_left A B))
  obtain ⟨D,hD,rough⟩ := uniform_side_ray hL compact (fun v hv => (spec v hv).2.2) hN
  have short : ∀ᶠ ε in 𝓝 (0:ℝ), 6*ε^50 < 1/2 :=
    (show ContinuousAt (fun x : ℝ => 6*x^50) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have hC := hD.trans (le_max_left D L)
  refine ⟨max D L,hC,?_⟩
  filter_upwards [samples,Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/4),
    short.filter_mono nhdsWithin_le_nhds] with ε build he hs
  intro P u q y s row entry cap first close disk
  have pos := he.1
  have letter (j : Index) : |PressureRows.D (Cartesian.e j) q.Φ (atLabel s y)| ≤ max A B := by
    rw [← Real.norm_eq_abs]
    exact (first [j] (by simp) (by rw [List.length_singleton]; omega)).2.trans (le_max_left _ _)
  obtain ⟨c,r,f,start,along⟩ := build (2*N) (by omega) q y s row entry cap letter close
    (disk.full_cylinder he (le_max_right _ _))
  have ray := rough ε s q c y r f start (fun t ht => (along t ht).1)
  have ray' : SideRay q c y N ε s (max D L) := by
    refine ⟨r,f,start,ray.regular,?_⟩
    intro t ht β hp hb
    have le := div_le_div_of_nonneg_right (le_max_left D L)
      (by positivity : 0 ≤ ε^(17*β.length+8))
    exact ⟨(ray.rough t ht β hp hb).1.trans le,(ray.rough t ht β hp hb).2.trans le⟩
  exact ray'.onCuts hN ⟨pos,he.2.trans (by norm_num)⟩ hs.le hA hC entry first
    (fun t ht => (along t ht).2.1.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_pos pos 41).le))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Interior.full_cylinder
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.cuts_in_ball
