import MHDFourCusp.PeakCorrection

/-!
# A linear error bound along the path of actual compression minima
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {v u : ℝ → ℝ} {i : Family} {t x τ C : ℝ}

theorem Control.distance (h : Control v u i C t x τ) (hc : 0 < C) (ht : t ∈ Icc (0:ℝ) 1) :
    dist (t,x,τ) ((0:ℝ),a₀ i,τ₀) ≤ (1+C+|offset v u i|)*t := by
  have ht₀ := ht.1
  have le : t^2 ≤ t := by rw [sq]; exact mul_le_of_le_one_right ht₀ ht.2
  have l : t^3 ≤ t := by rw [pow_succ]; exact (mul_le_of_le_one_right (sq_nonneg _) ht.2).trans le
  rw [Prod.dist_eq,Prod.dist_eq,Real.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg ht₀]
  refine max_le ?_ (max_le ?_ ?_)
  · nlinarith only [ht₀,hc,abs_nonneg (offset v u i)]
  · nlinarith only [ht₀,h.label,abs_nonneg (offset v u i)]
  · have e := abs_sub_abs_le_abs_sub (τ-τ₀) (offset v u i*t^2)
    rw [abs_mul,abs_of_nonneg (sq_nonneg t)] at e
    linarith only [e,ht₀,h.time,mul_le_mul_of_nonneg_left l hc.le,
      mul_le_mul_of_nonneg_left le (abs_nonneg (offset v u i))]

theorem control_shift (v u : ℝ → ℝ) (hc : 0 < C) :
    ∃ K > (0:ℝ), ∀ i t x τ, t ∈ Icc (0:ℝ) 1 → Control v u i C t x τ →
      |corr (data (velocity v u t)) i x τ - shift₀ i| ≤ K*t := by
  let R (i : Family) := 1+C+|offset v u i|
  have pos (i) : 0 ≤ R i := by unfold R; positivity
  choose k hk get using fun i => correction_bound (tilt_local v) (height_local u) (pos i) i
  obtain ⟨L,hL,le⟩ := positive_max (fun i => k i * R i)
  refine ⟨L,hL,?_⟩
  intro i t x τ ht g
  have e := g.distance hc ht
  have bound := get i t x τ (e.trans (mul_le_of_le_one_right (pos i) ht.2))
  exact bound.trans ((mul_le_mul_of_nonneg_left e (hk i).le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le i) ht.1))

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Control.distance
#print axioms MHDFourCusp.MHD.General.OnePeak.control_shift
