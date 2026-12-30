import MHDFourCusp.PeakSquare
import MHDFourCusp.PeakStable

/-!
# The compression at a new minimizer compared with a trial label
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def velocity (v u : ℝ → ℝ) := path (tilt v) (height u)
def tiltCost (v : ℝ → ℝ) (i : Family) := response i * v i.sign
def drop (v u : ℝ → ℝ) (i : Family) := loss curvature (tiltCost v i) (response i*u i.sign)

variable {v u : ℝ → ℝ} {i : Family} {t x C τ : ℝ}

theorem velocity_local (v u : ℝ → ℝ) (t : ℝ) : Local (velocity v u t) :=
  path_local (tilt_local v) (height_local u) t

structure Model (v u : ℝ → ℝ) (i : Family) (C x : ℝ) : Prop where
  lower : curvature/4 * (x-a₀ i)^2 ≤ pureSlope i x + peak
  error : |pureSlope i x - (-peak + curvature/2 * (x-a₀ i)^2)| ≤ C * |x-a₀ i|^3
  exact_eq : ∀ t, P (velocity v u t) i x =
    pureSlope i x + tiltCost v i*t*(x-a₀ i) + (response i*u i.sign)*t^2

theorem local_model (v u : ℝ → ℝ) (i : Family) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (a₀ i), Model v u i C x := by
  obtain ⟨d,hd,near⟩ := taylor_at i
  refine ⟨d,hd,?_⟩
  filter_upwards [near,tilt_deriv v i,height_deriv u i] with x hx hv hu
  refine ⟨hx.1,hx.2,?_⟩
  intro t
  rw [compression_eq (velocity_local v u t).smooth,velocity,
    path_deriv (tilt_local v) (height_local u),hv,hu,tiltCost]
  ring

theorem min_le {f : ℝ → ℝ} (h : Localization.Minimum f x τ) (y : ℝ) : f x ≤ f y := by
  rcases eq_or_ne y x with e|e
  · rw [e]
  · exact (h.strict y e).le

theorem estimate (hc : 0 < C) (ht : 0 ≤ t)
    (h : Localization.Minimum (P (velocity v u t) i) x τ)
    (ho : Model v u i C (a₀ i)) (hx : Model v u i C x)
    (hy : Model v u i C (a₀ i+trial curvature (tiltCost v i) t)) :
    |x-a₀ i| ≤ (4 * |tiltCost v i|/curvature)*t ∧
    |P (velocity v u t) i x + peak - drop v u i*t^2| ≤
      C*(4 * |tiltCost v i|/curvature)^3*t^3 := by
  let s := trial curvature (tiltCost v i) t
  have e := min_le h (a₀ i)
  have g := min_le h (a₀ i+s)
  have z := hy.error
  rw [hx.exact_eq t,ho.exact_eq t,value,sub_self,mul_zero,add_zero,add_le_add_iff_right] at e
  rw [hx.exact_eq t,hy.exact_eq t,add_sub_cancel_left,add_le_add_iff_right] at g
  rw [add_sub_cancel_left] at z
  rw [hx.exact_eq t,drop]
  exact compare_min curvature_pos ht hc hx.lower hx.error z e g _

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.velocity_local
#print axioms MHDFourCusp.MHD.General.OnePeak.local_model
#print axioms MHDFourCusp.MHD.General.OnePeak.min_le
#print axioms MHDFourCusp.MHD.General.OnePeak.estimate
