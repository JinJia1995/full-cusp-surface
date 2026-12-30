import MHDFourCusp.PressureAccuracy

/-!
# A uniform expansion of the spacing

First integrate in time at fixed pressure label. On the terminal
slice subtract the limiting quadratic. Its residual and first
derivative vanish at the origin. Two applications of the mean
value inequality therefore give an error with a factor α².
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal
open MHD MHD.PlaneEquations MHD.Linearized MHD.Pressure Regional Set Filter Topology
open PlaneRays (X)
open scoped ContDiff

variable {ε η D r R ρ l t b d s y x₀ B : ℝ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : Field} {i : Family} {q : Point} {K : Set State}

variable {L κ M : ℝ}

namespace GapEstimate

theorem quadratic {f g h : ℝ → ℝ} (hf : f 0 = 0) (hg : g 0 = 0)
    (hd : ∀ u, |u| ≤ |y| → HasDerivAt f (g u) u ∧ HasDerivAt g (h u) u ∧ |h u-κ| ≤ M)
    (hM : 0 ≤ M) :
    |g y-κ*y| ≤ M*|y| ∧ |f y-κ/2*y^2| ≤ M*y^2 := by
  let S := Icc (-|y|) |y|
  have h₀ : (0:ℝ) ∈ S := abs_le.mp (by rw [abs_zero]; exact abs_nonneg _)
  have hy : y ∈ S := abs_le.mp le_rfl
  have bound (z : ℝ) (hz : z ∈ S) : |g z-κ*z| ≤ M*|y| := by
    have ha := (convex_Icc (𝕜 := ℝ) (-|y|) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u => g u-κ*u) (f' := fun u => h u-κ)
      (fun u hu => by
        have he := (hd u (abs_le.mpr hu)).2.1.sub ((hasDerivAt_id' u).const_mul κ)
        rw [mul_one] at he
        exact he.hasDerivWithinAt)
      (fun u hu => by rw [Real.norm_eq_abs]; exact (hd u (abs_le.mpr hu)).2.2) h₀ hz
    simp only [Real.norm_eq_abs,hg,mul_zero,sub_zero] at ha
    exact ha.trans (mul_le_mul_of_nonneg_left (abs_le.mpr hz) hM)
  refine ⟨bound y hy,?_⟩
  have ha := (convex_Icc (𝕜 := ℝ) (-|y|) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => f u - κ/2*u^2) (f' := fun u => g u-κ*u)
    (fun u hu => by
      have he := (hd u (abs_le.mpr hu)).1.sub (((hasDerivAt_id' u).pow 2).const_mul (κ/2))
      refine he.hasDerivWithinAt.congr_deriv ?_
      norm_num
      ring)
    (fun u hu => by rw [Real.norm_eq_abs]; exact bound u hu) h₀ hy
  simpa only [Real.norm_eq_abs,hf,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_zero,
    mul_assoc,← pow_two,sq_abs] using ha

theorem vertical {f g : ℝ → ℝ} (hs : s ∈ Ioc l t) (d : ℝ)
    (hd : ∀ u ∈ Ioc l t, HasDerivWithinAt f (g u) (Ioc l t) u ∧ |g u+d| ≤ M) :
    |f s - f t - d*(t-s)| ≤ M*(t-s) := by
  have ht : t ∈ Ioc l t := right_mem_Ioc.mpr (hs.1.trans_le hs.2)
  have ha := (convex_Ioc (𝕜 := ℝ) l t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => f u + d*u) (f' := fun u => g u + d)
    (fun u hu => by
      have he := (hd u hu).1.add ((hasDerivAt_id' u).const_mul d).hasDerivWithinAt
      rw [mul_one] at he
      exact he)
    (fun u hu => by rw [Real.norm_eq_abs]; exact (hd u hu).2) ht hs
  simp only [Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hs.2),neg_sub] at ha
  rwa [show f s-f t-d*(t-s) = (f s + d*s)-(f t + d*t) by ring]

end GapEstimate

open GapEstimate

/-- The estimates on the pressure rectangle use the scaled initial
slope from the data. Neither coefficient is defined from the chart. -/
structure Accurate (ε η R L : ℝ) (U : Field) (τ a x : Family → ℝ) (i : Family)
    (w : Reference ε η R U τ a x i) : Prop where
  cost : 0 < L
  pos : 0 < ε
  all : ∀ q ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R, Accuracy ε η R L U τ a x i w q

namespace Accurate

variable {w : Reference ε η R U τ a x i}
  (h : Accurate ε η R L U τ a x i w)
include h

theorem terminal (hy : |y| < R/4) :
    |w.Jα (τ i,y) - (timingData i).curvature*y| ≤ L*(|y|+ε)*|y| ∧
    |w.J (τ i,y) - (timingData i).curvature/2*y^2| ≤ L*(|y|+ε)*y^2 := by
  have he : w.Jα (τ i,0) = 0 := (w.J_label w.center).deriv.symm.trans w.critical.2.1
  refine quadratic (f := fiber w.J (τ i)) (g := fiber w.Jα (τ i)) (h := fiber w.Jαα (τ i))
    w.critical.1 he ?_ (mul_nonneg h.cost.le (add_nonneg (abs_nonneg _) h.pos.le))
  intro u hu
  have hq : (τ i,u) ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R :=
    ⟨right_mem_Ioc.mpr w.ch.start,abs_lt.mp (hu.trans_lt hy)⟩
  refine ⟨w.J_label hq,w.Jα_label hq,(h.all _ hq).second.trans ?_⟩
  simpa only [distance,sub_self,mul_zero,add_zero] using
    mul_le_mul_of_nonneg_left (add_le_add_right hu ε) h.cost.le

theorem in_time (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (hy : |y| < R/4) :
    |w.J (s,y)-w.J (τ i,y) - ε*i.k*(τ i-s)| ≤ L*ε^2*(τ i-s) := by
  refine GapEstimate.vertical (f := fun u => w.J (u,y)) (g := fun u => w.Jt (u,y)) hs _ ?_
  intro u hu
  have hq : (u,y) ∈ outgoing (Ioc ((timingData i).time ε-η) (τ i)) R :=
    ⟨hu,abs_lt.mp hy⟩
  exact ⟨w.J_time hq,(h.all _ hq).time⟩

theorem expansion (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (hy : |y| < R/4) :
    |w.J (s,y) - (ε*i.k*(τ i-s) + (timingData i).curvature/2*y^2)| ≤
      L*(ε^2*(τ i-s) + (|y|+ε)*y^2) := by
  have ht := h.in_time hs hy
  have hv := (h.terminal hy).2
  have ha := (abs_add_le _ _).trans (add_le_add ht hv)
  convert ha using 1
  · congr 1
    ring
  · ring

theorem expansion_relative (hs : s ∈ Ioc ((timingData i).time ε-η) (τ i)) (hy : |y| < R/4) :
    |w.J (s,y) - (ε*i.k*(τ i-s) + (timingData i).curvature/2*y^2)| ≤
      L*(|y|+ε)*(ε*(τ i-s)+y^2) := by
  refine (h.expansion hs hy).trans ?_
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg h.cost.le (abs_nonneg y)) h.pos.le)
    (sub_nonneg.mpr hs.2)]

end Accurate
end MHDFourCusp.Terminal
end
