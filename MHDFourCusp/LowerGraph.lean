import MHDFourCusp.GraphHomotopy
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Lowering a graph near one point of a plateau

We lower a smooth, positive graph near x while leaving a neighborhood
of another point z untouched. The support of the change lies in the
original plateau, where the original derivative vanishes. Thus the
full slope margin is available for the cutoff. The new graph can also
be kept above a continuous lower graph that is strictly lower at x.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology
open PlaneFlow (Slope)
open scoped ContDiff

variable {H L F : ℝ → ℝ} {x z b : ℝ}

/-- The local modification and the exterior constant of the graph. -/
structure LowerGraph (H : ℝ → ℝ) (x z b : ℝ) (F : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ F
  positive : ∀ y, 0 < F y
  slope : Slope F
  tail : ∃ D, ∀ y, D ≤ |y| → F y = b
  below : ∀ y, F y ≤ H y
  strict : F x < H x
  flat : ∀ᶠ y in 𝓝 x, F y = F x
  same : F =ᶠ[𝓝 z] H

theorem LowerGraph.fixed (h : LowerGraph H x z b F) : F z = H z :=
  h.same.self_of_nhds

theorem LowerGraph.flat_tail (h : LowerGraph H x z b F) :
    ∃ D, ∀ y, D ≤ |y| → deriv F y = 0 := by
  obtain ⟨D,hd⟩ := h.tail
  exact ⟨D+1,deriv_flat_of_tail hd⟩

private theorem lower_slope {φ : ℝ → ℝ} {a r : ℝ}
    (hf : ContDiff ℝ ∞ H) (hs : Slope H)
    (hp : ContDiff ℝ ∞ φ) (hd : ∀ y, |a * deriv φ y| ≤ 1/2)
    (h₁ : ∀ y, dist y x < r → H y = H x)
    (h₂ : ∀ y, r/2 ≤ dist y x → φ y = 0) (hr : 0 < r) :
    Slope (fun y => H y - a * φ y) := by
  have d (y : ℝ) : ‖deriv (fun y => H y - a * φ y) y‖ ≤ 1/2 := by
    rw [Real.norm_eq_abs,deriv_sub (hf.differentiable (by simp) y)
      ((hp.differentiable (by simp) y).const_mul a),
      deriv_const_mul a (hp.differentiable (by simp) y)]
    have hc : ContinuousAt (fun v => dist v x) y := continuousAt_id.dist continuousAt_const
    rcases lt_or_ge (dist y x) r with hy|hy
    · have he : H =ᶠ[𝓝 y] fun _ => H x :=
        (hc.eventually_lt continuousAt_const hy).mono fun v hv => h₁ v hv
      rw [he.deriv_eq,deriv_const',zero_sub,abs_neg]
      exact hd y
    · have he : φ =ᶠ[𝓝 y] fun _ => 0 :=
        (continuousAt_const.eventually_lt hc ((half_lt_self hr).trans_le hy)).mono
          fun v hv => h₂ v hv.le
      rw [he.deriv_eq,deriv_const',mul_zero,sub_zero]
      exact deriv_bound hs y
  intro y u
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun v _ => (hf.sub (contDiff_const.mul hp)).differentiable (by simp) v)
    (fun v _ => d v) (mem_univ u) (mem_univ y)
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- A graph between L and H, with a strict gap from H on a smaller
plateau around x. Only continuity of L at x is needed. -/
theorem lower_graph_between (hf : ContDiff ℝ ∞ H) (hp : ∀ y, 0 < H y) (hs : Slope H)
    (ht : ∃ D, ∀ y, D ≤ |y| → H y = b) (hx : ∀ᶠ y in 𝓝 x, H y = H x)
    (hz : z ≠ x) (hl : ContinuousAt L x) (hle : ∀ y, L y ≤ H y) (hlt : L x < H x) :
    ∃ F, LowerGraph H x z b F ∧ ∀ y, L y ≤ F y := by
  let q := min (H x) (H x - L x) / 2
  have hq : 0 < q := half_pos (lt_min (hp x) (sub_pos.mpr hlt))
  have h₀ : q < min (H x) (H x - L x) :=
    half_lt_self (lt_min (hp x) (sub_pos.mpr hlt))
  have hg : ∀ᶠ y in 𝓝 x, q < H x - L y :=
    continuousAt_const.eventually_lt (continuousAt_const.sub hl) (lt_min_iff.mp h₀).2
  obtain ⟨u,hu,sub⟩ := Metric.mem_nhds_iff.mp (hx.and hg)
  let r := min u (dist z x)
  have hr : 0 < r := lt_min hu (dist_pos.mpr hz)
  have near (y : ℝ) (hy : dist y x < r) : H y = H x ∧ q < H x - L y :=
    sub ((Metric.mem_ball).mpr (hy.trans_le (min_le_left _ _)))
  let φ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have zero (y : ℝ) (hy : r/2 ≤ dist y x) : φ y = 0 := φ.zero_of_le_dist hy
  have hcomp : HasCompactSupport (deriv φ) := φ.hasCompactSupport.fderiv_apply ℝ 1
  obtain ⟨C,hC⟩ := hcomp.exists_bound_of_continuous
    (hφ.continuous_deriv (by simp))
  let a := min q ((1/2) / (1 + |C|))
  have ha : 0 < a := lt_min hq (by positivity)
  have haq : a ≤ q := min_le_left _ _
  have hda (y : ℝ) : |a * deriv φ y| ≤ 1/2 := by
    rw [abs_mul,abs_of_pos ha]
    have hu' : |deriv φ y| ≤ 1 + |C| := by
      rw [← Real.norm_eq_abs]
      exact (hC y).trans ((le_abs_self C).trans (le_add_of_nonneg_left zero_le_one))
    exact (mul_le_mul_of_nonneg_left hu' ha.le).trans
      ((le_div_iff₀ (by positivity : 0 < 1 + |C|)).mp (min_le_right _ _))
  let F (y : ℝ) := H y - a * φ y
  have same (y) (hy : r/2 ≤ dist y x) : F y = H y := by simp [F,zero y hy]
  have bound (y) : 0 < F y ∧ L y ≤ F y := by
    rcases lt_or_ge (dist y x) r with hy|hy
    · obtain ⟨e,g⟩ := near y hy
      have small : a * φ y ≤ q := (mul_le_of_le_one_right ha.le φ.le_one).trans haq
      unfold F
      rw [e]
      exact ⟨sub_pos.mpr (small.trans_lt (lt_min_iff.mp h₀).1),by linarith only [small,g]⟩
    · rw [same y ((half_lt_self hr).le.trans hy)]
      exact ⟨hp y,hle y⟩
  have plateau : ∀ᶠ y in 𝓝 x, F y = H x - a := by
    filter_upwards [Metric.ball_mem_nhds x (show 0 < r/4 by positivity)] with y hy
    have hi : φ y = 1 := φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
    have hn := near y ((Metric.mem_ball.mp hy).trans (by linarith : r/4 < r))
    simp only [F,hn.1,hi,mul_one]
  have he := plateau.self_of_nhds
  refine ⟨F,⟨hf.sub (contDiff_const.mul hφ),fun y => (bound y).1,
    lower_slope hf hs hφ hda (fun y hy => (near y hy).1) zero hr,?_,
    fun y => sub_le_self _ (mul_nonneg ha.le φ.nonneg),he.trans_lt (sub_lt_self _ ha),
    plateau.mono (fun _ h => h.trans he.symm),?_⟩,fun y => (bound y).2⟩
  · obtain ⟨D,hd⟩ := ht
    refine ⟨max D (|x|+r/2),fun y hy => ?_⟩
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp hy
    have he' := abs_sub_le y x 0
    rw [sub_zero,sub_zero] at he'
    exact (same y (by rw [Real.dist_eq];linarith only [he',h₂])).trans (hd y h₁)
  · have hd : r/2 < dist z x := (half_lt_self hr).trans_le (min_le_right _ _)
    have hc : ContinuousAt (fun v => dist v x) z := continuousAt_id.dist continuousAt_const
    exact (continuousAt_const.eventually_lt hc hd).mono fun y hy => same y hy.le

/-- Lower only the chosen plateau, keeping the given second point
and its neighborhood fixed. -/
theorem lower_graph (hf : ContDiff ℝ ∞ H) (hp : ∀ y, 0 < H y) (hs : Slope H)
    (ht : ∃ D, ∀ y, D ≤ |y| → H y = b) (hx : ∀ᶠ y in 𝓝 x, H y = H x) (hz : z ≠ x) :
    ∃ F, LowerGraph H x z b F := by
  obtain ⟨F,h,_⟩ := lower_graph_between (L := fun _ => 0) hf hp hs ht hx hz
    continuousAt_const (fun y => (hp y).le) (hp x)
  exact ⟨F,h⟩

end MHDFourCusp.Regional
end
