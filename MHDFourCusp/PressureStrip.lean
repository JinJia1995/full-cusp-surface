import MHDFourCusp.PressureInverse

/-!
# Uniform width in the normalized pressure variable

The half-width is chosen from the derivative of the initial projection.
The error in this derivative and the displacement of the central label
are then made small at fixed width.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.Pressure
open Cusp.FromGraph PlaneEquations
open Set Filter
open scoped Topology ContDiff
noncomputable section

def initialSlope (i : Family) (a : ℝ) :=
  row (slope i) (deriv (projected i) a • column i rest)

theorem initialSlope_center (i : Family) : initialSlope i (firstLabel i) = 1 := scale i

theorem initialSlope_continuous (i : Family) : Continuous (initialSlope i) := by
  have hp : ContDiff ℝ ∞ (projected i) :=
    (magnetosonicRow i rest).contDiff.comp profile_smooth
  exact (row (slope i)).continuous.comp ((hp.continuous_deriv (by simp)).smul continuous_const)

theorem width (i : Family) : ∃ r : ℝ, 0 < r ∧
    ∀ (I : Set ℝ) (f : Scalar) (b : ℝ), |b-firstLabel i| ≤ r →
    (∀ t ∈ I, |f (t,b)| ≤ r/8) →
    (∀ t ∈ I, ∀ a ∈ Icc (b-r) (b+r),
      |deriv (fiber f t) a - initialSlope i a| ≤ 1/4) → Strip f I b r := by
  have hc := (initialSlope_continuous i).continuousAt (x := firstLabel i)
  obtain ⟨s,hs,hd⟩ := Metric.continuousAt_iff.mp hc (1/4) (by norm_num)
  refine ⟨s/3, by positivity, ?_⟩
  intro I f b hb hm he
  refine ⟨by positivity,hm,?_⟩
  intro t ht a ha
  have ha' : dist a (firstLabel i) < s := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1,ha.2,(abs_le.mp hb).1,(abs_le.mp hb).2]
  have hl := hd ha'
  rw [Real.dist_eq, initialSlope_center, abs_lt] at hl
  linarith only [hl.1, (abs_le.mp (he t ht a ha)).1]

namespace Strip
variable {f : Scalar} {I : Set ℝ} {b r t α : ℝ} (h : Strip f I b r)
include h

theorem inverse_continuous (ht : t ∈ I) (ha : |α| < r/4) :
    ContinuousAt (fiber (inverse f b r) t) α := by
  rw [Metric.continuousAt_iff]
  intro ε he
  refine ⟨min (r/4-|α|) (ε/2), lt_min (sub_pos.mpr ha) (half_pos he), ?_⟩
  intro β hβ
  rw [Real.dist_eq,lt_min_iff] at hβ
  have hb : |β| ≤ r/4 := by
    linarith only [abs_sub_abs_le_abs_sub β α,hβ.1]
  have hs := h.spec (q := (t,α)) ht ha.le
  have bd := h.displacement (q := (t,β)) ht hb (Ioo_subset_Icc_self hs.1)
  have hh : f (t,inverse f b r (t,α)) = α := hs.2.1
  change |inverse f b r (t,β) - inverse f b r (t,α)| ≤
    2 * |β - f (t,inverse f b r (t,α))| at bd
  rw [hh] at bd
  rw [Real.dist_eq]
  exact bd.trans_lt (by linarith only [hβ.2])

theorem inverse_deriv (ht : t ∈ I) (ha : |α| < r/4) :
    HasDerivAt (fiber (inverse f b r) t)
      (deriv (fiber f t) (inverse f b r (t,α)))⁻¹ α := by
  have hx := Ioo_subset_Icc_self (h.spec (q := (t,α)) ht ha.le).1
  refine HasDerivAt.of_local_left_inverse (h.inverse_continuous ht ha) (h.deriv_at ht hx)
    ((show (0:ℝ) < 1/2 by norm_num).trans_le (h.derivative t ht _ hx)).ne' ?_
  filter_upwards [continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds ha)] with β hβ
  exact (h.spec (q := (t,β)) ht (show |β| < r/4 from hβ).le).2.1

theorem spacing {X : Scalar} (ht : t ∈ I) (ha : |α| < r/4)
    (hx : DifferentiableAt ℝ (fiber X t) (inverse f b r (t,α))) :
    deriv (fiber X t ∘ fiber (inverse f b r) t) α =
      deriv (fiber X t) (inverse f b r (t,α)) /
      deriv (fiber f t) (inverse f b r (t,α)) := by
  rw [div_eq_mul_inv]
  exact (hx.hasDerivAt.comp α (h.inverse_deriv ht ha)).deriv

end Strip
end
end MHDFourCusp.MHD.Pressure
