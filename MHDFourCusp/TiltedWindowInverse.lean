import MHDFourCusp.TiltedChartPressureWindow
import MHDFourCusp.LocalPressure

/-! Recover a smooth pressure chart from the unique physical roots on
the restarted window. The local inverse is used only as a germ; the
representative retained on the whole window is the pressure root. -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Set Filter Topology
open Divergence (Point Field Scalar)
open scoped ContDiff Topology

private theorem ray_label (z : Point) (x : ℝ) : label (restartRayAt z x) = x := by
  unfold restartRayAt
  rw [map_add,map_smul,label_b,smul_eq_mul,mul_one,add_sub_cancel]

private theorem ray_hasDeriv (z : Point) (x : ℝ) :
    HasDerivAt (restartRayAt z) db x := by
  simpa only [one_smul,restartRayAt] using
    (((hasDerivAt_id' x).sub_const (label z)).smul_const db).const_add z

def windowPressure (u : Field) (e : Eigen) (z : Point) (x : ℝ) :=
  e.ℓ (u (restartRayAt z x))

/-- Uniqueness is compared on an open physical bracket at each nearby
pulled label. No equality of derivatives on the restart surface is
assumed. -/
theorem same_window_root_germ {u : Field} {e : Eigen} {c : ℝ} {z : Point}
    {L R φ ψ : Scalar}
    (hφ : ∀ᶠ w in 𝓝 z, φ w ∈ Ioo (L w) (R w) ∧
      windowPressure u e w (φ w) = label w+c)
    (hψ : ∀ᶠ w in 𝓝 z, ψ w ∈ Ioo (L w) (R w) ∧
      windowPressure u e w (ψ w) = label w+c)
    (hmono : ∀ᶠ w in 𝓝 z, StrictMonoOn (windowPressure u e w) (Ioo (L w) (R w))) :
    φ =ᶠ[𝓝 z] ψ := by
  filter_upwards [hφ,hψ,hmono] with w hf hg hm
  exact hm.injOn hf.1 hg.1 (hf.2.trans hg.2.symm)

/-- A root in the physical bracket is an ordinary smooth pressure
coordinate whenever the physical normal derivative there is positive. -/
theorem chosen_window_inverse {u : Field} {e : Eigen} {c : ℝ} {z : Point}
    {L R φ : Scalar}
    (hL : ContinuousAt L z) (hR : ContinuousAt R z)
    (hφ : ∀ᶠ w in 𝓝 z, φ w ∈ Ioo (L w) (R w) ∧
      windowPressure u e w (φ w) = label w+c)
    (hmono : ∀ᶠ w in 𝓝 z, StrictMonoOn (windowPressure u e w) (Ioo (L w) (R w)))
    (hS : ContDiffAt ℝ ∞ u (restartRayAt z (φ z)))
    (hp : 0 < deriv (windowPressure u e z) (φ z)) :
    ContDiffAt ℝ ∞ φ z ∧ InverseAt ⟨u,φ,e⟩ c (restartRayAt z (φ z)) := by
  let p := restartRayAt z (φ z)
  have hl := hφ.self_of_nhds
  have hz : forward u e.ℓ c p = z := by
    unfold forward
    have hlv : e.ℓ (u p) = label z+c := hl.2
    rw [hlv,add_sub_cancel_right,show label p = φ z from ray_label z _]
    change z + (φ z-label z) • db + (label z-φ z) • db = z
    rw [add_assoc,← add_smul]
    rw [show φ z-label z+(label z-φ z)=0 by ring,zero_smul,add_zero]
  have hu' : HasDerivAt (fun x => u (restartRayAt z x))
      (fderiv ℝ u p db) (φ z) :=
    (hS.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt _ (ray_hasDeriv z _)
  have hd : HasDerivAt (windowPressure u e z) (pressureX e.ℓ (jetAt u p)) (φ z) :=
    e.ℓ.hasFDerivAt.comp_hasDerivAt _ hu'
  have hpx : 0 < pressureX e.ℓ (jetAt u p) := by rwa [← hd.deriv]
  obtain ⟨ψ,hInv,hSψ⟩ := inverse_of_smooth e c
    (show (2 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) hS hpx.ne'
  rw [hz] at hSψ
  have hψz : ψ z = φ z := by
    have h := hInv.anchor
    rw [hz,show label p = φ z from ray_label z _] at h
    exact h
  have hψLevel := hInv.coordinate
  rw [hz] at hψLevel
  have hψ : ∀ᶠ w in 𝓝 z, ψ w ∈ Ioo (L w) (R w) ∧
      windowPressure u e w (ψ w) = label w+c := by
    have hIn : ψ z ∈ Ioo (L z) (R z) := by rw [hψz]; exact hl.1
    filter_upwards [hL.eventually_lt hSψ.continuousAt hIn.1,
      hSψ.continuousAt.eventually_lt hR hIn.2,hψLevel] with w hw₁ hw₂ hw
    exact ⟨⟨hw₁,hw₂⟩,hw⟩
  have he := same_window_root_germ hφ hψ hmono
  have hg : (Chart.mk u φ e).graph =ᶠ[𝓝 z] (Chart.mk u ψ e).graph := by
    filter_upwards [he] with w hw
    simp only [graph,hw]
  have hLeft := hInv.left
  have hRight := hInv.right
  rw [hz] at hRight
  refine ⟨hSψ.congr_of_eventuallyEq he,⟨?_,?_,?_⟩⟩
  · rw [hz]
    exact (hSψ.congr_of_eventuallyEq he).of_le (WithTop.coe_le_coe.mpr le_top)
  · have hw : Tendsto (forward u e.ℓ c) (𝓝 p) (𝓝 z) := hz ▸
      (forward_smooth hS e.ℓ c).continuousAt
    filter_upwards [hw.eventually hg,hLeft] with w h₀ h₁
    exact h₀.trans h₁
  · rw [hz]
    filter_upwards [hg,hRight] with w h₀ h₁
    rw [h₀]
    exact h₁

end MHDFourCusp.MHD.PressureRows.Chart
#print axioms MHDFourCusp.MHD.PressureRows.Chart.same_window_root_germ
#print axioms MHDFourCusp.MHD.PressureRows.Chart.chosen_window_inverse
