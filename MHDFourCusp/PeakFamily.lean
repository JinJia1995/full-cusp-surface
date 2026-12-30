import MHDFourCusp.PeakControl

/-!
# Uniform initial tests and expansions on a compact interval of velocities
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

theorem positive_max {I : Type*} [Finite I] (f : I → ℝ) :
    ∃ C > (0:ℝ), ∀ i, f i ≤ C := by
  obtain ⟨C,h⟩ := Finite.bddAbove_range f
  exact ⟨max C 1,lt_max_of_lt_right zero_lt_one,
    fun i => (h (mem_range_self i)).trans (le_max_left _ _)⟩

theorem right_interval {p : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0:ℝ), p t) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ ∀ t ∈ Icc (0:ℝ) r, p t := by
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h
  refine ⟨min r 1,lt_min hr zero_lt_one,min_le_right _ _,?_⟩
  intro t ht
  apply sub
  rw [Metric.mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact ht.2.trans (min_le_left _ _)

abbrev Segment (r : ℝ) := ↥(Icc (0:ℝ) r)

theorem family (v u : ℝ → ℝ) :
    ∃ C > (0:ℝ), ∃ r > (0:ℝ), r ≤ 1 ∧
      ∃ a τ : Segment r → Family → ℝ, ∀ s : Segment r,
        InitialTest (background b₀) (data (velocity v u s)) (a s) (τ s) ∧
        ∀ i, Control v u i C s (a s i) (τ s i) := by
  choose c d hd run using control_one v u
  obtain ⟨C,hC,le⟩ := positive_max c
  obtain ⟨η,hη,small⟩ := Prescribed.common_radius d hd
  obtain ⟨δ,hδ,ok⟩ := stable (lt_min hη zero_lt_one)
  have b := path_small (tilt_local v) (height_local u) 3 hδ
  obtain ⟨r,hr,h₁,all⟩ := right_interval ((eventually_all.mpr run).and b)
  have g (s : Segment r) :
      ∃ a τ, InitialTest (background b₀) (data (velocity v u s)) a τ ∧
        ∀ i, Control v u i C s (a i) (τ i) := by
    obtain ⟨test,h⟩ := all s s.property
    have hp := velocity_local v u s
    obtain ⟨a,τ,h₀,near⟩ := ok _ hp.smooth hp.compact h
    refine ⟨a,τ,h₀,?_⟩
    intro i
    have val := test i ⟨s.property.1,s.property.2.trans h₁⟩ _ _
      (Localization.of_initial_test h₀ i) ((lt_min_iff.mp (near i).1).1.trans_le (small i))
      (lt_min_iff.mp (near i).2).2
    exact val.increase s.property.1 (le i)
  choose a τ k using g
  exact ⟨C,hC,r,hr,h₁,a,τ,k⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.positive_max
#print axioms MHDFourCusp.MHD.General.OnePeak.right_interval
#print axioms MHDFourCusp.MHD.General.OnePeak.family
