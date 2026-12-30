import MHDFourCusp.FirstLimitRoof

/-!
# Uniform room on fixed angular disks

The bottom disk for a restart must be chosen before its lifespan a.
Consequently pointwise convergence at the centre alone would be insufficient
to ensure that the entire bottom lies strictly below all contact graphs.
A finite net is used only to choose the tail of the approximating sequence.
-/
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace MHDFourCusp.Cauchy.FirstLimit
open Cusp Cartesian FullAtlas Set Filter Topology

variable {f : Filter ℕ} {T X : Y 2 → ℝ} {A Z : ℕ → Y 2 → ℝ} {t δ R x x₀ a : ℝ}

theorem later (low : ∀ y, t ≤ T y)
    (price : ∀ j y z, |A j y-A j z| ≤ ‖y-z‖)
    (time : ∀ y, Tendsto (fun j => A j y) f (𝓝 (T y))) (y : Y 2) (ha : 0 < a) :
    ∀ᶠ j in f, ∀ z : Y 2, ‖z-y‖ ≤ 1 → t-a < A j z := by
  obtain ⟨D,_,fin,cover⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall y 1) (half_pos ha)
  have on_net : ∀ᶠ j in f, ∀ w ∈ D, t-a/2 < A j w :=
    (eventually_all_finite fin).2 fun w _ =>
      (time w).eventually (lt_mem_nhds ((sub_lt_self t (half_pos ha)).trans_le (low w)))
  filter_upwards [on_net] with j ok z hz
  obtain ⟨w,hw,hwz⟩ := mem_iUnion₂.mp (cover (Metric.mem_closedBall.mpr
    ((dist_eq_norm z y).trans_le hz)))
  have small := (price j z w).trans_lt ((dist_eq_norm z w).symm.trans_lt (Metric.mem_ball.mp hwz))
  linarith only [ok w hw,(abs_lt.mp small).1]

def reach (R δ : ℝ) : ℝ := min 1 (min (R/16) (δ/16))

theorem reach_pos (hr : 0 < R) (hd : 0 < δ) : 0 < reach R δ := by unfold reach; positivity

theorem off (low : ∀ y, t ≤ T y)
    (price : ∀ j y z, |A j y-A j z| ≤ ‖y-z‖)
    (space : ∀ j y z, |Z j y-Z j z| ≤ ‖y-z‖)
    (time : ∀ y, Tendsto (fun j => A j y) f (𝓝 (T y)))
    (place : ∀ y, Tendsto (fun j => Z j y) f (𝓝 (X y)))
    (hr : 0 < R) (hd : 0 < δ) (ha : 0 < a) (y : Y 2)
    (whereX : |X y-x₀| ≤ R/4) (core : |x-x₀| < R/4)
    (away : δ ≤ gap T X t x y) :
    ∀ᶠ j in f, ∀ (s u : ℝ) (z : Y 2), s ≤ t-a → |u-x| ≤ reach R δ → ‖z-y‖ ≤ reach R δ →
      s < A j z ∧ δ/2 ≤ A j z-s+|u-Z j z| ∧ |u-Z j z| < R := by
  have h := reach_pos hr hd
  filter_upwards [later low price time y ha,(time y).eventually (Metric.ball_mem_nhds _ h),
    (place y).eventually (Metric.ball_mem_nhds _ h)] with j late ta za s u z hs hu hz
  have dt := Metric.mem_ball.mp ta
  have dx := Metric.mem_ball.mp za
  rw [Real.dist_eq] at dt dx
  have rt : reach R δ ≤ δ/16 := (min_le_right _ _).trans (min_le_right _ _)
  have rr : reach R δ ≤ R/16 := (min_le_right _ _).trans (min_le_left _ _)
  have tl := (abs_le.mp ((price j z y).trans hz)).1
  have xl := (space j z y).trans hz
  have ht := (abs_lt.mp dt).1
  refine ⟨hs.trans_lt (late z (hz.trans (min_le_left _ _))),?_,?_⟩
  · unfold gap at away
    have ux : |x-u| ≤ reach R δ := (abs_sub_comm _ _).trans_le hu
    linarith only [away,ht,tl,xl,dx,hs,ha,rt,hd,ux,
      abs_sub_le x u (X y),abs_sub_le u (Z j z) (X y),abs_sub_le (Z j z) (Z j y) (X y)]
  · have v : |u-Z j z| = |Z j z-u| := abs_sub_comm _ _
    linarith only [v,hu,xl,dx,rr,whereX,core,hr,abs_sub_comm x₀ x,abs_sub_comm x u,
      abs_sub_le (Z j z) (Z j y) u,abs_sub_le (Z j y) (X y) u,
      abs_sub_le (X y) x₀ u,abs_sub_le x₀ x u]

end MHDFourCusp.Cauchy.FirstLimit
end
#print axioms MHDFourCusp.Cauchy.FirstLimit.off
