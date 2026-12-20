import Strip
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A spatial mollifier for a periodic perturbation

We smooth on the covering space. A period that holds almost everywhere
becomes an exact period of each regularization. The outer radius is
bounded by the margin reserved in the support interval, including
for the first term of the sequence.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {r : ℝ}

def smoothingBump (n : ℕ) (hr : 0 < r) (i : ℕ) : ContDiffBump (0 : Point n) :=
  let s := min r (1 / ((i : ℝ) + 1))
  have hs : 0 < s := lt_min hr (by positivity)
  ⟨s/2,s,half_pos hs,half_lt_self hs⟩

def kernel (hr : 0 < r) (i : ℕ) : Point n → ℝ :=
  (smoothingBump n hr i).normed volume

theorem radius_tends_to_zero (n : ℕ) (hr : 0 < r) :
    Tendsto (fun i => (smoothingBump n hr i).rOut) atTop (𝓝 0) := by
  have h := (tendsto_const_nhds (x := r)).min tendsto_one_div_add_atTop_nhds_zero_nat
  rw [min_eq_right hr.le] at h
  exact h

theorem kernel_small (hr : 0 < r) (i : ℕ) {z : Point n} (hz : kernel hr i z ≠ 0) :
    ‖z‖ < (smoothingBump n hr i).rOut := by
  have mem : z ∈ Function.support ((smoothingBump n hr i).normed volume) := hz
  rw [ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right] at mem
  exact mem

def mollify (hr : 0 < r) (i : ℕ) (g : Point n → E) (x : Point n) : E :=
  ∫ y, kernel hr i y • g (x-y)

omit [FiniteDimensional ℝ E] in
theorem mollify_smooth (hr : 0 < r) (i : ℕ) {g : Point n → E}
    (hg : LocallyIntegrable g volume) : ContDiff ℝ ∞ (mollify hr i g) := by
  let φ := smoothingBump n hr i
  exact HasCompactSupport.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (f := φ.normed volume) φ.hasCompactSupport_normed φ.contDiff_normed hg

theorem mollify_ae (hr : 0 < r) {g : Point n → E}
    (hg : LocallyIntegrable g volume) :
    ∀ᵐ x ∂volume, Tendsto (fun i => mollify hr i g x) atTop (𝓝 (g x)) := by
  letI := FiniteDimensional.complete ℝ E
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
    (radius_tends_to_zero n hr) (Eventually.of_forall fun i => by
      change (smoothingBump n hr i).rOut ≤ 2 * ((smoothingBump n hr i).rOut / 2)
      linarith only) hg

omit [FiniteDimensional ℝ E] in
theorem mollify_period (hr : 0 < r) (i : ℕ) {g : Point n → E} {v : Point n}
    (per : ∀ᵐ x ∂volume, g (x+v) = g x) : Function.Periodic (mollify hr i g) v := by
  intro x
  apply integral_congr_ae
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae per]
    with y hy
  change g (x-y+v) = g (x-y) at hy
  rw [add_sub_right_comm,hy]

omit [FiniteDimensional ℝ E] in
theorem mollify_support (hr : 0 < r) (i : ℕ) {g : Point n → E} {P D₀ : ℝ}
    (out : ∀ᵐ x ∂volume, D₀ ≤ |x 0-P| → g x = 0)
    (x : Point n) (far : D₀+(smoothingBump n hr i).rOut ≤ |x 0-P|) : mollify hr i g x = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [(quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae out]
    with y hy
  change D₀ ≤ |(x-y) 0-P| → g (x-y) = 0 at hy
  change kernel hr i y • g (x-y) = 0
  by_cases h : kernel hr i y = 0
  · rw [h,zero_smul]
  have size := kernel_small hr i h
  have one := norm_le_pi_norm y 0
  rw [Real.norm_eq_abs] at one
  have tri : |x 0-P| ≤ |(x-y) 0-P| + |y 0| := by
    have eq : (x-y) 0-P+y 0 = x 0-P := by rw [Pi.sub_apply]; ring
    exact (congrArg abs eq.symm).le.trans (abs_add_le _ _)
  rw [hy (by linarith only [size,one,far,tri]),smul_zero]

end
end Cusp.Cartesian
