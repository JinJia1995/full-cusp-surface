import MHDFourCusp.MovingCutoff

/-!
# Energy comparison on two smooth graphs

We use the original current to measure the perturbation. Its
transformation, time weight and moving cutoff enter the proof
only. The current is allowed to have either sign of normal flux.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory
open scoped ContDiff

def transport (R G : ℝ → ℝ) (H : ℝ) (F : Flux) := lift R (cone H (weighted G F))

structure Section (b : Box) (H : ℝ) : Prop where
  zero : b.start = 0
  last : b.stop ≤ 1
  center : ∀ y, |y| < H → b.χ y = 1

structure Region (R : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 2 R
  positive : ∀ y, 0 ≤ R y
  slope : ∀ y, |deriv R y| ≤ 1/2

structure Comparison (b : Box) (R G : ℝ → ℝ) (F : Flux) : Prop where
  graph : Region R
  coeff : Continuous G
  smooth : b.On (fun x => ∀ j, ContDiffAt ℝ 1 (F j) (push R x))
  periodic : ∀ i, Function.Periodic (F (.y i)) (b.shift i)
  speed : b.On (fun x => |F .a (push R x)| ≤ 7/4 * F .t (push R x))
  estimate : b.On (fun x => totalDiv F (push R x) ≤ G (clock (push R x)) * F .t (push R x))

variable {b : Box} {R G : ℝ → ℝ} {F : Flux} {H : ℝ} {x : Point} {z : Space}

theorem density_pos (h : |F .a x| ≤ 7/4 * F .t x) : 0 ≤ F .t x := by
  linarith only [h,abs_nonneg (F .a x)]

theorem tilt (h : |F .a (push R x)| ≤ 7/4 * F .t (push R x))
    (hr : Region R) (hc : clock x ∈ Icc (0:ℝ) 1) :
    1/8 * F .t (push R x) ≤ lift R F .t x := by
  have ht := abs_of_nonneg hc.1
  have hl := mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_left (abs_nonneg (deriv R (axis x))) hc.2)
    (abs_nonneg (F .a (push R x)))
  have h₁ := le_abs_self (clock x * deriv R (axis x) * F .a (push R x))
  rw [abs_mul,abs_mul,ht] at h₁
  change _ ≤ F .t (push R x) - clock x * deriv R (axis x) * F .a (push R x)
  linarith only [h,h₁,hl,mul_le_mul_of_nonneg_right (hr.slope (axis x))
    (abs_nonneg (F .a (push R x)))]

theorem transport_t (R G : ℝ → ℝ) (H : ℝ) (F : Flux) (x : Point) :
    transport R G H F .t x =
      mask H (push R x) * damp G (clock (push R x)) * lift R F .t x := by
  simp only [transport,lift,cone_eq,weighted]
  ring

theorem Section.interval (s : Section b H) {t : ℝ} (ht : t ∈ Icc b.start b.stop) :
    t ∈ Icc (0:ℝ) 1 := ⟨s.zero ▸ ht.1,ht.2.trans s.last⟩

theorem Section.slope (s : Section b H) (h : |z 0| < H) : b.slope z = 0 := by
  have he : b.χ =ᶠ[𝓝 (z 0)] fun _ => 1 :=
    ((continuousAt_id.abs.eventually_lt continuousAt_const h).mono fun y hy => s.center y hy)
  rw [Box.slope,he.deriv_eq,deriv_const,mul_zero]

theorem edge_zero (s : Section b H) (hr : Region R) (G : ℝ → ℝ) (F : Flux) :
    b.edge (transport R G H F) = 0 := by
  have h (t) (ht : t ∈ Icc b.start b.stop) : b.collar (transport R G H F) t = 0 := by
    have hz (z : Space) :
        b.slope z * transport R G H F .a (event t z) = 0 := by
      by_cases ha : |z 0| < H
      · rw [s.slope ha,zero_mul]
      have h₀ : 0 ≤ clock (push R (event t z)) := by
        rw [clock_push,clock_event]
        exact mul_nonneg (s.interval ht).1 (hr.positive _)
      have h₁ : H ≤ |axis (push R (event t z))| := by
        rw [axis_push,axis_event]
        exact le_of_not_gt ha
      simp only [transport,lift,cone_eq,outside h₀ h₁,zero_mul,mul_zero]
    simp only [Box.collar,hz,integral_zero]
  unfold Box.edge
  calc
    _ = ∫ _ in b.start..b.stop, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rwa [uIcc_of_le b.time]
    _ = 0 := by simp

namespace Comparison
variable (a : Comparison b R G F)
include a

theorem transformed (H : ℝ) : b.RegularFlux (transport R G H F) := by
  apply lift_regular a.graph.smooth
  · exact fun t ht z hz => trim_smooth H (-1) (trim_smooth H 1
      (weight_smooth a.coeff (a.smooth t ht z hz)))
  · exact trim_periodic H (-1) (trim_periodic H 1 (weight_periodic G a.periodic))

theorem transformed_nonpos (H : ℝ) :
    b.On (fun x => totalDiv (transport R G H F) x ≤ 0) := by
  intro t ht z hz
  have hf := a.smooth t ht z hz
  have hw := weight_smooth a.coeff hf
  have h₁ := a.speed t ht z hz
  have hc : Causal F (push R (event t z)) := by
    unfold Causal
    linarith only [h₁,density_pos h₁]
  have hc' : Causal (weighted G F) (push R (event t z)) := causal_mul (damp_pos _ _).le hc
  have hd := weight_nonpos a.coeff (fun j => (hf j).differentiableAt (by decide))
    (a.estimate t ht z hz)
  have hy := cone_nonpos H hw hc' hd
  have he : ∀ j, DifferentiableAt ℝ (cone H (weighted G F) j) (push R (event t z)) :=
    fun j => (trim_smooth H (-1) (trim_smooth H 1 hw) j).differentiableAt (by decide)
  rw [transport,divergence a.graph.smooth he]
  exact mul_nonpos_of_nonneg_of_nonpos (a.graph.positive _) hy

theorem mass (s : Section b H) :
    b.mass (transport R G H F .t) b.stop ≤ b.mass (transport R G H F .t) b.start := by
  have h := a.transformed H
  have h₀ : b.Joint (fun _ => 0) := continuousOn_const
  have hs := h.total.volume_le h₀ (a.transformed_nonpos H)
  have he : b.volume (fun _ => 0) = 0 := by simp [Box.volume,Box.mass]
  rw [h.conservation,edge_zero s a.graph G F,add_zero]
  exact add_le_of_nonpos_right (hs.trans_eq he)

end Comparison
end MHDFourCusp.MHD.CartesianEnergy
end
