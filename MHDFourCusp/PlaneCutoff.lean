import MHDFourCusp.PlaneGlobal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Localization of a scalar velocity

For a compact subset of the regular region the cutoff preserves the
original velocity on a neighborhood. This lets us compare trajectories
even if they have been constructed with different cutoffs.
-/

set_option autoImplicit false
namespace MHDFourCusp.PlaneFlow
open Filter Set Topology
open scoped ContDiff
noncomputable section

private structure Cutoff (S K : Set Point) (χ : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  bounds : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1
  outside : ∀ z ∉ S, ∀ᶠ w in 𝓝 z, χ w = 0
  inside : ∀ z ∈ K, ∀ᶠ w in 𝓝 z, χ w = 1

private theorem cutoff {S K : Set Point} (hs : IsOpen S) (hk : IsCompact K) (sub : K ⊆ S) :
    ∃ χ, Cutoff S K χ := by
  apply hk.induction_on (p := fun k => ∃ χ, Cutoff S k χ)
  · exact ⟨fun _ => 0,contDiff_const,HasCompactSupport.of_support_subset_isCompact isCompact_empty (by simp [Function.support]),fun _ => ⟨le_rfl,zero_le_one⟩,
      fun _ _ => Eventually.of_forall (fun _ => rfl),by simp⟩
  · rintro _ _ e ⟨χ,h⟩
    exact ⟨χ,{ h with inside := fun x hx => h.inside x (e hx) }⟩
  · rintro _ _ ⟨χ,hχ⟩ ⟨ψ,hψ⟩
    refine ⟨fun x => χ x + (1-χ x)*ψ x, hχ.smooth.add
      ((contDiff_const.sub hχ.smooth).mul hψ.smooth),
      hχ.compact.add (hψ.compact.mul_left (f := fun x => 1-χ x)),?_,?_,?_⟩
    · intro z
      obtain ⟨a,b⟩ := hχ.bounds z
      obtain ⟨c,d⟩ := hψ.bounds z
      exact ⟨add_nonneg a (mul_nonneg (sub_nonneg.mpr b) c),
        by linarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr d)]⟩
    · intro z hz
      filter_upwards [hχ.outside z hz,hψ.outside z hz] with w hw hw'
      simp [hw,hw']
    · rintro z (hz|hz)
      · filter_upwards [hχ.inside z hz] with w hw
        simp [hw]
      · filter_upwards [hψ.inside z hz] with w hw
        simp [hw]
  · intro x hx
    obtain ⟨d,hd,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hs.mem_nhds (sub hx))
    let φ : ContDiffBump x := ⟨d/2,d,half_pos hd,half_lt_self hd⟩
    refine ⟨Metric.ball x (d/2),mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hd)),φ,φ.contDiff,φ.hasCompactSupport,
      fun _ => ⟨φ.nonneg,φ.le_one⟩,?_,?_⟩
    · intro z hz
      have h : d < dist z x := lt_of_not_ge fun e => hz (hsub e)
      filter_upwards [(continuous_id.dist (continuous_const (y := x))).continuousAt
        (x := z) |>.eventually (lt_mem_nhds h)] with w hw
      exact φ.zero_of_le_dist (le_of_lt hw)
    · intro z hz
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact φ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)

def safe (V : Scalar) :=
  interior {z | ContDiffAt ℝ ∞ V z ∧ |V z| < 2}

theorem mem_safe {V : Scalar} {z : Point}
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ V w) (b : |V z| < 2) : z ∈ safe V :=
  mem_interior_iff_mem_nhds.mpr (h.and (h.self_of_nhds.continuousAt.abs.eventually
    (gt_mem_nhds b)))

theorem localize {V : Scalar} {K : Set Point} (hk : IsCompact K) (sub : K ⊆ safe V) :
    ∃ F, Global F ∧ ∀ z ∈ K, F =ᶠ[𝓝 z] V := by
  obtain ⟨χ,hχ⟩ := cutoff isOpen_interior hk sub
  refine ⟨fun w => χ w * V w, ⟨?_, hχ.compact.mul_right, ?_⟩, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ safe V
    · have h : ContDiffAt ℝ ∞ V z ∧ |V z| < 2 := by
        exact (show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ V w ∧ |V w| < 2 from
          mem_interior_iff_mem_nhds.mp hz).self_of_nhds
      exact hχ.smooth.contDiffAt.mul h.1
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hχ.outside z hz] with w hw
      simp [hw]
  · intro z
    by_cases hz : z ∈ safe V
    · have h : ContDiffAt ℝ ∞ V z ∧ |V z| < 2 := by
        exact (show ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ V w ∧ |V w| < 2 from
          mem_interior_iff_mem_nhds.mp hz).self_of_nhds
      rw [abs_mul,abs_of_nonneg (hχ.bounds z).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ.bounds z).2).trans h.2.le
    · simp [(hχ.outside z hz).self_of_nhds]
  · intro z hz
    filter_upwards [hχ.inside z hz] with w hw
    simp [hw]

end
end MHDFourCusp.PlaneFlow

