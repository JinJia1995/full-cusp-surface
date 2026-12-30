import MHDFourCusp.PeakReciprocal

/-!
# From the model on two neighborhoods to the actual four leading times
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {v u : ℝ → ℝ} {i : Family} {x τ C t : ℝ}

def offset (v u : ℝ → ℝ) (i : Family) := drop v u i / peak^2

structure Control (v u : ℝ → ℝ) (i : Family) (C t x τ : ℝ) : Prop where
  label : |x-a₀ i| ≤ C*t
  time : |τ-τ₀-offset v u i*t^2| ≤ C*t^3

theorem Control.increase {D : ℝ} (h : Control v u i C t x τ) (ht : 0 ≤ t) (le : C ≤ D) :
    Control v u i D t x τ :=
  ⟨h.label.trans (mul_le_mul_of_nonneg_right le ht),
    h.time.trans (mul_le_mul_of_nonneg_right le (by positivity))⟩

theorem control_one (v u : ℝ → ℝ) (i : Family) :
    ∃ C : ℝ, ∃ η > (0:ℝ), ∀ᶠ t in 𝓝 (0:ℝ), t ∈ Icc (0:ℝ) 1 →
      ∀ x τ, Localization.Minimum (P (velocity v u t) i) x τ →
      dist x (a₀ i) < η → dist τ τ₀ < 1 → Control v u i C t x τ := by
  obtain ⟨c,hc,g⟩ := local_model v u i
  obtain ⟨η,hη,near⟩ := Metric.mem_nhds_iff.mp g
  let A := 4 * |tiltCost v i|/curvature
  let B := c*A^3
  let D := drop v u i
  let K := (τ₀+1)*(B/peak + (B+|D|) * |D|/peak^2)
  have hp := curvature_pos
  have hb : 0 ≤ B := by unfold B A; positivity
  have hy : Tendsto (fun t => a₀ i + trial curvature (tiltCost v i) t)
      (𝓝 (0:ℝ)) (𝓝 (a₀ i)) := by
    have h : Continuous (fun t => a₀ i + trial curvature (tiltCost v i) t) := by
      unfold trial
      fun_prop
    simpa only [ContinuousAt,trial,mul_zero,add_zero] using (h.continuousAt (x := 0))
  refine ⟨max A K,η,hη,?_⟩
  filter_upwards [hy.eventually g] with t hyt ht x τ h hx hs
  obtain ⟨l,e⟩ := estimate hc ht.1 h g.self_of_nhds (near (Metric.mem_ball.mpr hx)) hyt
  have cut : τ ≤ τ₀+1 := by rw [Real.dist_eq] at hs; linarith only [(abs_lt.mp hs).2]
  have b : |-P (velocity v u t) i x - peak + D*t^2| ≤ B*t^3 := by
    rw [show -P (velocity v u t) i x - peak + D*t^2 =
      -(P (velocity v u t) i x + peak - D*t^2) by ring,abs_neg]
    exact e
  exact ⟨l.trans (mul_le_mul_of_nonneg_right (le_max_left A K) ht.1),
    (invert hb ht cut (neg_pos.mpr h.negative) h.time b).trans
      (mul_le_mul_of_nonneg_right (le_max_right A K) (pow_nonneg ht.1 _))⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Control.increase
#print axioms MHDFourCusp.MHD.General.OnePeak.control_one
