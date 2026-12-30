import MHDFourCusp.TiltedClockPullback

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pull back an arbitrary native current through a triangular clock.
In particular this introduces no derivative of the clock into the
divergence defect of a quadratic current. -/
theorem clock_divergence
    (t : E →L[ℝ] ℝ) (s b : E) (y : Fin 2 → E) (g : E → ℝ) (x : E)
    (Ft Fb : E → ℝ) (Fy : Fin 2 → E → ℝ)
    (ht : t s = 1) (hb : t b = 0) (hy : ∀ i, t (y i) = 0)
    (hg : DifferentiableAt ℝ g x) (hgs : D s g x = 0) (hgb : D b g x = 0)
    (ha : ∀ i, HasD x s (fun z => t z * D (y i) g z) (D (y i) g x))
    (hFt : DifferentiableAt ℝ Ft (clockChange t s g x))
    (hFb : DifferentiableAt ℝ Fb (clockChange t s g x))
    (hFy : ∀ i, DifferentiableAt ℝ (Fy i) (clockChange t s g x)) :
    D s (fun z => Ft (clockChange t s g z) -
      ∑ i, (t z * D (y i) g z) * Fy i (clockChange t s g z)) x +
    D b (fun z => g z * Fb (clockChange t s g z)) x +
    (∑ i, D (y i) (fun z => g z * Fy i (clockChange t s g z)) x) =
      g x * (D s Ft (clockChange t s g x) + D b Fb (clockChange t s g x) +
        ∑ i, D (y i) (Fy i) (clockChange t s g x)) := by
  have hs (F : E → ℝ) (hF : DifferentiableAt ℝ F (clockChange t s g x)) :
      HasD x s (F ∘ clockChange t s g) (g x * D s F (clockChange t s g x)) := by
    have h := (HasD.eval hF (g x • s)).comp (z := x) (a := s)
      (f := clockChange t s g) (clockChange_time t s g x hg ht hgs)
    exact h.change (by simp only [D,map_smul,smul_eq_mul])
  have hside (j : E) (hj : t j = 0) (F : E → ℝ)
      (hF : DifferentiableAt ℝ F (clockChange t s g x)) :
      HasD x j (F ∘ clockChange t s g)
        (D j F (clockChange t s g x) + (t x * D j g x) * D s F (clockChange t s g x)) := by
    have h := (HasD.eval hF (j + (t x * D j g x) • s)).comp (z := x) (a := j)
      (f := clockChange t s g) (clockChange_side t s g x j hg hj)
    exact h.change (by simp only [D,map_add,map_smul,smul_eq_mul])
  have hnormal := (HasD.eval hg b).smul (hside b hb Fb hFb)
  have hsideprod i := (HasD.eval hg (y i)).smul (hside (y i) (hy i) (Fy i) (hFy i))
  have htimeprod i := (ha i).smul (hs (Fy i) (hFy i))
  have htime := (hs Ft hFt).sub ((htimeprod 0).add (htimeprod 1))
  simp only [Fin.sum_univ_two]
  have h₁ := htime.value
  have h₂ := hnormal.value
  have h₃ := (hsideprod 0).value
  have h₄ := (hsideprod 1).value
  simp only [smul_eq_mul,Function.comp_apply] at h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,h₄,hgb]
  ring

end MHDFourCusp.MHD.PressureRows

namespace MHDFourCusp.MHD.PressureWord
open Cusp Filter Topology
open PressureRows (D Axis dy clockChange clock_divergence)
open Divergence (dt)

theorem actual_clock_divergence
    (t : Point →L[ℝ] ℝ) (b : Point) (g : Point → ℝ) (x : Point)
    (Ft Fb : Point → ℝ) (Fy : Axis → Point → ℝ)
    (ht : t dt = 1) (hb : t b = 0) (hy : ∀ i : Axis, t (dy i) = 0)
    (hg : ContDiffAt ℝ 2 g x) (h0 : ∀ᶠ z in 𝓝 x, D dt g z = 0)
    (hgb : D b g x = 0)
    (hFt : DifferentiableAt ℝ Ft (clockChange t dt g x))
    (hFb : DifferentiableAt ℝ Fb (clockChange t dt g x))
    (hFy : ∀ i : Axis, DifferentiableAt ℝ (Fy i) (clockChange t dt g x)) :
    D dt (fun z => Ft (clockChange t dt g z) -
      ∑ i, (t z * D (dy i) g z) * Fy i (clockChange t dt g z)) x +
    D b (fun z => g z * Fb (clockChange t dt g z)) x +
    (∑ i : Axis, D (dy i) (fun z => g z * Fy i (clockChange t dt g z)) x) =
      g x * (D dt Ft (clockChange t dt g x) + D b Fb (clockChange t dt g x) +
        ∑ i : Axis, D (dy i) (Fy i) (clockChange t dt g x)) :=
  clock_divergence t dt b dy g x Ft Fb Fy ht hb hy
    (hg.differentiableAt (by decide)) h0.self_of_nhds hgb
    (fun i => actual_clock_slope_D t g x i ht hg h0) hFt hFb hFy

end MHDFourCusp.MHD.PressureWord
