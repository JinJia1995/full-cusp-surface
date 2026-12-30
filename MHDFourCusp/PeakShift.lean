import MHDFourCusp.PeakTests
import MHDFourCusp.PeakUniform
import MHDFourCusp.GeneralControl

/-!
# Continuity of all four bounded corrections near the zero velocity
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {D δ : ℝ}

variable {a τ : I → Family → ℝ}

theorem correction_zero {x t : Family → ℝ}
    (h : InitialTest (background b₀) (data 0) x t) (i : Family) :
    corr (data 0) i (x i) (t i) = shift₀ i := by
  have m : Localization.Minimum (pureSlope i) (x i) (t i) := Localization.of_initial_test h i
  have e : x i = a₀ i := by
    by_contra ne
    exact (not_lt_of_ge (min_le m _)) ((minimum i).strict _ ne)
  rw [shift_origin,m.time,e,← (minimum i).time]

theorem SmoothFamily.correction [CompactSpace I] (h : SmoothFamily V D)
    (hm : ∀ s, InitialTest (background b₀) (data (V s)) (a s) (τ s)) (hd : 0 < δ) :
    ∃ r > (0:ℝ), ∀ s, (∀ x, |V s x| ≤ r) →
      ∀ i, |corr (data (V s)) i (a s i) (τ s i) - shift₀ i| < δ := by
  have hc (i : Family) : Continuous (fun s => corr (data (V s)) i (a s i) (τ s i)) := by
    have g := (timing_continuous (b := fun _ : I => b₀)
      (fun _ => critical_mem) continuous_const h.support hm
      (h.pair_jets (fun s => (hm s).profile)) i).2.2.1
    simp_rw [timingData_σ] at g
    exact g
  apply uniform_zero h.eval
  intro s hs
  refine eventually_all.mpr fun i => ?_
  apply ((hc i).sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const
  have hz := hm s
  change |corr (data (V s)) i (a s i) (τ s i) - shift₀ i| < δ
  rw [hs] at hz ⊢
  rw [correction_zero hz i,sub_self,abs_zero]
  exact hd

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.correction_zero
#print axioms MHDFourCusp.MHD.General.OnePeak.SmoothFamily.correction
